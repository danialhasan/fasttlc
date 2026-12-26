//! Command-line driver (port of main.ts). Accepts TLC's flags and prints TLC-compatible output,
//! including `-tool` framing, `-dump`, the XMLExporter emulation and the `java` command-line shim.
use crate::cfg::parse_config;
use crate::checker::*;
use crate::eval::StateRef;
use crate::host::{timestamp, Host, HostRef};
use crate::intern::*;
use crate::liveness::model_check;
use crate::model::*;
use crate::modules::{def_level, Loader, SourceResolver, Sym};
use crate::pprint::ppr;
use crate::stdlib::{build_stdlib, global_defs};
use crate::value::fmt;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

pub const VERSION: &str = env!("CARGO_PKG_VERSION");

// ---- path helpers (pure string operations: no file-system access) ----
/// On Windows, backslashes are separators too; everything is handled with forward slashes, which
/// Windows file APIs accept.
fn norm(p: &str) -> String {
    if cfg!(windows) { p.replace('\\', "/") } else { p.to_string() }
}
/// A Windows drive prefix such as `C:` at the start of a path.
fn drive(p: &str) -> Option<&str> {
    let b = p.as_bytes();
    if cfg!(windows) && b.len() >= 2 && b[1] == b':' && b[0].is_ascii_alphabetic() { Some(&p[..2]) } else { None }
}
pub fn path_join(a: &str, b: &str) -> String {
    let (a, b) = (norm(a), norm(b));
    if b.starts_with('/') || drive(&b).is_some() || a.is_empty() {
        return b;
    }
    if a.ends_with('/') { format!("{}{}", a, b) } else { format!("{}/{}", a, b) }
}
pub fn path_resolve(cwd: &str, p: &str) -> String {
    let full = path_join(cwd, p);
    let (prefix, rest) = match drive(&full) {
        Some(d) => (d.to_string(), &full[2..]),
        None => (String::new(), &full[..]),
    };
    let mut parts: Vec<&str> = vec![];
    for seg in rest.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            s => parts.push(s),
        }
    }
    format!("{}/{}", prefix, parts.join("/"))
}
fn last_sep(p: &str) -> Option<usize> {
    if cfg!(windows) { p.rfind(['/', '\\']) } else { p.rfind('/') }
}
pub fn dirname(p: &str) -> String {
    match last_sep(p) {
        Some(0) => "/".to_string(),
        Some(i) => p[..i].to_string(),
        None => ".".to_string(),
    }
}
pub fn basename<'a>(p: &'a str, ext: &str) -> &'a str {
    let b = match last_sep(p) {
        Some(i) => &p[i + 1..],
        None => p,
    };
    if !ext.is_empty() && b.ends_with(ext) && b.len() > ext.len() { &b[..b.len() - ext.len()] } else { b }
}

fn commas(n: f64) -> String {
    let s = format!("{}", n.round() as i64);
    let (neg, digits) = match s.strip_prefix('-') {
        Some(d) => (true, d.to_string()),
        None => (false, s),
    };
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    if neg { format!("-{}", out) } else { out }
}

/// The value of a variable in TLC syntax; `null` for a variable the state leaves unassigned (only the
/// last state of a simulation trace that an action did not completely specify has such variables).
pub(crate) fn var_text(s: &StateRef, i: usize) -> String {
    if s.is_undef(i) { "null".to_string() } else { fmt(&s.get(i)) }
}
pub fn state_text(model: &Model, s: &StateRef) -> String {
    let vars = &model.vars;
    if vars.len() == 1 {
        return format!("{} = {}\n", vars[0].name, ppr(&var_text(s, 0)));
    }
    let mut out = String::new();
    for (i, v) in vars.iter().enumerate() {
        out += &format!("/\\ {} = {}\n", v.name, ppr(&var_text(s, i)));
    }
    out
}
/// The Java stand-in announces itself as TLC 2.19 (the tla2tools 1.7.4 release), which names a step after
/// the operator alone: `Run`. TLC since 1.8.0, which the `everystate` command follows, adds the arguments:
/// `Run(TRUE)`. Either way the error trace and the edges of `-dump dot,actionlabels` use the same name.
pub static TLC_2_19_NAMES: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
fn action_args(a: &Action) -> &str {
    if TLC_2_19_NAMES.load(std::sync::atomic::Ordering::Relaxed) {
        ""
    } else {
        &a.params
    }
}
pub fn action_label(a: Option<&Action>) -> String {
    match a {
        None => "<Initial predicate>".to_string(),
        Some(a) => format!("<{}{} line {}, col {} to line {}, col {} of module {}>", a.name, action_args(a), a.loc[0], a.loc[1], a.loc[2], a.loc[3], a.module),
    }
}

pub(crate) struct Reporter {
    pub(crate) tool: bool,
    pub(crate) host: HostRef,
    /// Simulation mode only: the label of the first state of a trace (TLC names the initial predicate
    /// there instead of printing `<Initial predicate>`).
    pub(crate) init_label: RefCell<Option<String>>,
}
impl Reporter {
    // cls: 0 none, 1 error, 2 bug, 3 warning, 4 state
    pub(crate) fn msg(&self, code: u32, cls: u32, text: &str) {
        if self.tool {
            self.host.print(&format!("@!@!@STARTMSG {}:{} @!@!@\n{}\n@!@!@ENDMSG {} @!@!@\n", code, cls, text, code));
        } else {
            let prefix = match cls {
                1 => "Error: ",
                3 => "Warning: ",
                4 => "State ",
                _ => "",
            };
            self.host.print(&format!("{}{}\n", prefix, text));
        }
    }
    fn plain(&self, text: &str) {
        self.host.print(&format!("{}\n", text));
    }
    pub(crate) fn now(&self) -> String {
        timestamp(self.host.now_ms())
    }
}

/// Exact mapping from Java TLC's `EC.ExitStatus.errorConstantToExitStatus(int)`.
pub(crate) fn ec_exit_code(code: u32) -> Option<i32> {
    match code {
        0 => Some(0),
        // FAILURE_SPEC_EVAL
        2103 | 2109 | 2115 | 2147 => Some(75),
        // VIOLATION_ASSUMPTION (false or evaluation error for ASSUME / POSTCONDITION / _POSSIBLE)
        2104 | 2105 | 2404 | 2405 | 2780 => Some(10),
        // VIOLATION_SAFETY
        2107 | 2110 => Some(12),
        // VIOLATION_LIVENESS (and action-property evaluation error)
        2108 | 2112 | 2113 | 2116 => Some(13),
        // FAILURE_SAFETY_EVAL
        2111 | 2146 => Some(76),
        // VIOLATION_DEADLOCK
        2114 => Some(11),
        // VIOLATION_ASSERT
        2132 => Some(14),
        // ERROR_SPEC_PARSE
        2171 | 3002 => Some(150),
        // ERROR_CONFIG_PARSE
        2222..=2245 | 2272..=2274 | 2280 | 2281 | 5001..=5007 => Some(151),
        // FAILURE_LIVENESS_EVAL
        2253 => Some(77),
        // Unmapped / general error codes in Java TLC EC.ExitStatus (default -> 255),
        // including simulation empty-init (2118) and constraint-filtered empty-init (2256).
        2118 | 2256 => Some(255),
        _ => None,
    }
}

pub(crate) fn exit_code(status: &str) -> i32 {
    match status {
        "ok" => 0,
        "assumption" => 10,
        "deadlock" => 11,
        "invariant" | "invariant-init" => 12,
        "action-property" | "implied-init" | "liveness" => 13,
        "incomplete" | "init-error" => 75,
        _ => 255,
    }
}

/// TLC's exit status for the result of a run (`EC.errorConstantToExitStatus`).
pub(crate) fn exit_of(res: &CheckResult) -> i32 {
    if let Some(code) = res.code {
        if let Some(ec) = ec_exit_code(code) {
            return ec;
        }
    }
    if res.call_stack.is_some() {
        return 75;
    }
    // TLC: a temporal counterexample completed during the search ends the run like an invariant violation
    if res.finite {
        return 12;
    }
    if res.status == "error" {
        if let Some(msg) = &res.message {
            if msg.starts_with("The state store failed:")
                || msg.starts_with("Internal error:")
                || msg.starts_with("Failed to write the trace file:")
                || msg.contains("StackOverflowError")
            {
                return 255;
            }
            if msg.starts_with("The first argument of Assert evaluated to FALSE") {
                return 14;
            }
            if msg.starts_with("Evaluating invariant ") {
                return 76;
            }
            if msg.starts_with("Evaluating action property ") {
                return 13;
            }
        }
        return 75;
    }
    exit_code(res.status)
}

/// Java TLC's FP64 polynomial table has 131 entries (indices 0..=130).
const MAX_FP_INDEX: i32 = 130;
/// Java TLC's `FPSet.isValid(int)` accepts 0..=30.
const MAX_FP_BITS: i32 = 30;

fn json_str(s: &str, o: &mut String) {
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            '\x08' => o.push_str("\\b"),
            '\x0c' => o.push_str("\\f"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
}

/// The `-json` result line (also what the WebAssembly API returns).
pub fn result_json(model: &Model, res: &CheckResult, extended: bool) -> String {
    let counts = format!(",\"generated\":{},\"distinct\":{},\"queue\":{},\"depth\":{}", res.generated, res.distinct, res.queue, res.depth);
    result_json_with(model, res, extended, &counts)
}

/// `result_json` with the given text for the state counts (simulation mode reports its own).
pub fn result_json_with(model: &Model, res: &CheckResult, extended: bool, counts: &str) -> String {
    let mut o = String::with_capacity(256);
    o.push_str("{\"status\":");
    json_str(res.status, &mut o);
    if let Some(n) = &res.name {
        o.push_str(",\"name\":");
        json_str(n, &mut o);
    }
    if let Some(m) = &res.message {
        o.push_str(",\"message\":");
        json_str(m, &mut o);
    }
    o.push_str(counts);
    if let Some(l) = res.loop_to {
        o.push_str(&format!(",\"loopTo\":{}", l));
    }
    if extended {
        if res.status == "liveness" {
            o.push_str(",\"loopAction\":");
            match res.loop_action {
                Some(a) => json_str(&model.actions[a].name, &mut o),
                None => o.push_str("null"),
            }
        }
        if let Some(c) = res.code {
            o.push_str(&format!(",\"code\":{}", c));
        }
        o.push_str(",\"vars\":[");
        for (j, v) in model.vars.iter().enumerate() {
            if j > 0 {
                o.push(',');
            }
            json_str(&v.name.to_string(), &mut o);
        }
        o.push(']');
    }
    if let Some(tr) = &res.trace {
        o.push_str(",\"trace\":[");
        for (i, t) in tr.iter().enumerate() {
            if i > 0 {
                o.push(',');
            }
            o.push_str("{\"action\":");
            match t.action {
                Some(a) => json_str(&model.actions[a].name, &mut o),
                None => o.push_str("null"),
            }
            o.push_str(",\"state\":{");
            for (j, v) in model.vars.iter().enumerate() {
                if j > 0 {
                    o.push(',');
                }
                json_str(&v.name.to_string(), &mut o);
                o.push(':');
                json_str(&var_text(&t.state, j), &mut o);
            }
            o.push_str("}}");
        }
        o.push(']');
    }
    o.push('}');
    o
}

fn is_invariant_level_config_error(msg: &str) -> bool {
    let Some(rest) = msg.strip_prefix("The invariant ") else {
        return false;
    };
    let Some(ident) = rest.strip_suffix(" is not a state predicate (it has primed variables or temporal operators).") else {
        return false;
    };
    !ident.is_empty() && !ident.chars().any(char::is_whitespace)
}

fn setup_error_code(kind: &str, msg: &str) -> i32 {
    if kind == "config" {
        if is_invariant_level_config_error(msg) {
            76
        } else {
            151
        }
    } else {
        150
    }
}

fn setup_error_json_with_code(e: &Fail, code: Option<i32>) -> (String, i32) {
    let (kind, msg) = match e {
        Fail::Tla(t) => (t.kind, t.msg.clone()),
        Fail::Check { message, .. } => ("error", message.clone()),
        Fail::Found => ("error", "internal error".to_string()),
    };
    let mut o = String::from("{\"status\":\"setup-error\",\"kind\":");
    json_str(kind, &mut o);
    o.push_str(",\"message\":");
    json_str(&msg, &mut o);
    o.push('}');
    let exit = code.unwrap_or_else(|| setup_error_code(kind, &msg));
    (o, exit)
}

pub fn setup_error_json(e: &Fail) -> (String, i32) {
    setup_error_json_with_code(e, None)
}

struct CliEvents<'r> {
    rep: &'r Reporter,
    json: bool,
    first: bool,
}
impl Events for CliEvents<'_> {
    fn init_done(&mut self, init_generated: u64, init_distinct: u64) {
        if self.json {
            return;
        }
        self.first = false;
        let rep = self.rep;
        rep.msg(2189, 0, "Computing initial states...");
        if init_generated == init_distinct {
            rep.msg(2190, 0, &format!("Finished computing initial states: {} distinct state{} generated at {}.", init_distinct, if init_distinct == 1 { "" } else { "s" }, rep.now()));
        } else {
            rep.msg(
                2191,
                0,
                &format!("Finished computing initial states: {} state{} generated, with {} of them distinct at {}.", init_generated, if init_generated == 1 { "" } else { "s" }, init_distinct, rep.now()),
            );
        }
    }
    fn progress(&mut self, depth: u32, generated: u64, distinct: u64, queue: u64) {
        if self.json {
            return;
        }
        let rep = self.rep;
        rep.msg(
            2200,
            0,
            &format!("Progress({}) at {}: {} states generated, {} distinct states found, {} states left on queue.", depth, rep.now(), commas(generated as f64), commas(distinct as f64), commas(queue as f64)),
        );
    }
    fn note(&mut self, text: &str) {
        if !self.json {
            self.rep.plain(text);
        }
    }
    fn liveness(&mut self, phase: &str, branches: usize, depth: u32, generated: u64, distinct: u64) {
        if self.json {
            return;
        }
        let rep = self.rep;
        match phase {
            "branches" => rep.msg(2212, 0, &format!("Implied-temporal checking--satisfiability problem has {} branches.", branches)),
            // "start": the check of the complete graph at the end; "current": a periodic check of the
            // graph of the `distinct` states expanded so far (TLC prints no progress line before that
            // one); "off": -lncheck off, the end of the search without a check
            "start" | "current" | "off" => {
                if !rep.tool && phase != "current" {
                    rep.msg(
                        2200,
                        0,
                        &format!("Progress({}) at {}: {} states generated, {} distinct states found, 0 states left on queue.", depth, rep.now(), commas(generated as f64), commas(distinct as f64)),
                    );
                }
                if phase != "off" {
                    rep.msg(
                        2192,
                        0,
                        &format!(
                            "Checking {}temporal properties for the {} state space with {} total distinct states at ({})",
                            if branches > 1 { format!("{} branches of ", branches) } else { String::new() },
                            if phase == "start" { "complete" } else { "current" },
                            distinct as usize * branches,
                            rep.now()
                        ),
                    );
                }
            }
            _ => rep.msg(2267, 0, &format!("Finished checking temporal properties in 00s at {}", rep.now())),
        }
    }
}

const USAGE: &str = concat!("fasttlc ", env!("CARGO_PKG_VERSION"), " - a TLA+ model checker (TLC-compatible command line)\n\nUsage: fasttlc [options] SPEC[.tla]\n\n  -config FILE        configuration file (default: SPEC.cfg)\n  -deadlock           do not check for deadlock\n  -simulate [num=N][,file=PREFIX]   random simulation: generate N behaviors instead of all states\n                      (without num=N it runs until an error is found; with -json the default is 1000)\n  -depth N            simulation: maximal length of a behavior (default 100)\n  -seed N, -aril N    simulation: seed of the random choices (the same seed repeats the run)\n  -tool               machine-readable output (TLC's -tool message framing)\n  -dump [dot[,actionlabels]] FILE   write the reachable state graph\n  -dumpTrace json FILE   write the counterexample, if there is one, as JSON\n  -json               print a single JSON result object instead of TLC-style output\n  -workers N|auto     search with N threads (auto: one per core); the result is the same as with 1\n  -store sqlite:FILE  keep the states found in the SQLite database FILE instead of in memory\n                      (one worker; needs a build with the sqlite feature)\n  -lncheck default|final|off   when temporal properties are checked: during the search and at the\n                      end (default), at the end only (final), never (off)\n  -strict-sany        enforce Java SANY syntax, shadowing, LET ordering, and arity checks (exit 150)\n  -fp N, -metadir DIR, ...   accepted for compatibility\n\n       fasttlc conform [options] -trace TRACE SPEC[.tla]\n\n  checks that a recorded run of the real system (JSON Lines) is a behaviour of the spec;\n  exit status 0 conforms, 20 does not conform (see: fasttlc conform -help)\n\nExit status: 0 success, 10 assumption, 11 deadlock, 12 safety, 13 liveness, 150 parse error, 151 config error.\n");

/// `-store sqlite:FILE`: the provider that keeps the states in that database.
#[cfg(feature = "sqlite")]
fn open_store(file: &str) -> Result<Box<dyn crate::store::StateStore>, String> {
    // EVERYSTATE_STORE_CHUNK: bytes per chunk (test hook)
    let chunk = std::env::var("EVERYSTATE_STORE_CHUNK").ok().and_then(|v| v.parse().ok());
    Ok(Box::new(crate::store::sql::File::open(file, chunk)?))
}
#[cfg(not(feature = "sqlite"))]
fn open_store(_: &str) -> Result<Box<dyn crate::store::StateStore>, String> {
    Err("this build has no SQLite state store".into())
}

/// The number of cores, which is what `-workers auto` means.
fn cores() -> usize {
    #[cfg(not(target_arch = "wasm32"))]
    return std::thread::available_parallelism().map_or(1, |n| n.get());
    #[cfg(target_arch = "wasm32")]
    1
}

/// `-workers N` with N > 1. EVERYSTATE_PAR_MIN (smallest level searched in parallel; setting it also
/// starts the workers at once) and EVERYSTATE_PAR_CHUNK (states per unit of work) are test hooks.
#[cfg(not(target_arch = "wasm32"))]
fn par_config(workers: usize, root_name: &str, cfg_text: String, sources: Vec<(String, String)>) -> Option<ParConfig> {
    if workers < 2 {
        return None;
    }
    let num = |k: &str| std::env::var(k).ok().and_then(|v| v.parse::<usize>().ok());
    let min = num("EVERYSTATE_PAR_MIN");
    Some(ParConfig {
        workers,
        factory: crate::par::model_factory(root_name.to_string(), cfg_text, sources),
        min_frontier: min.unwrap_or(64).max(1),
        eager: min.is_some(),
        chunk: num("EVERYSTATE_PAR_CHUNK").unwrap_or(0),
    })
}
#[cfg(target_arch = "wasm32")]
fn par_config(_: usize, _: &str, _: String, _: Vec<(String, String)>) -> Option<ParConfig> {
    None
}

#[derive(Debug)]
pub struct Dump {
    pub file: String,
    pub dot: bool,
    pub opts: String,
}

/// Parsed command-line options for a `fasttlc` model-checking invocation.
pub struct Opts {
    pub spec: String,
    pub config: Option<String>,
    pub deadlock: bool,
    pub tool: bool,
    pub json: bool,
    pub strict_sany: bool,
    pub workers: usize,
    pub lncheck: LnCheck,
    pub sim: crate::simulate::SimArgs,
    pub store_file: Option<String>,
    pub dump: Option<Dump>,
    /// `-dumpTrace json FILE`
    pub dump_trace: Option<String>,
    pub fp_index: Option<i32>,
    pub fp_bits: Option<i32>,
    pub fp_mem: Option<f64>,
    pub max_set_size: Option<i32>,
    pub coverage: Option<i32>,
    pub checkpoint: Option<i32>,
    pub metadir: Option<String>,
    pub jvm_props: BTreeMap<String, String>,
    pub cdot: Option<bool>,
    pub warnings: Vec<String>,
}

/// Immediate exit produced by CLI argument parsing (`-help`, `-version`, or an invalid/unsupported flag).
#[derive(Debug)]
pub struct CliExit {
    pub code: i32,
    pub stdout: String,
    pub stderr: String,
}

impl CliExit {
    fn ok(stdout: String) -> Self {
        Self { code: 0, stdout, stderr: String::new() }
    }
    fn err(json: bool, msg: &str, with_usage: bool) -> Self {
        if json {
            let mut o = String::from("{\"status\":\"cli-error\",\"message\":");
            json_str(msg, &mut o);
            o.push_str("}\n");
            Self { code: 1, stdout: o, stderr: format!("{}\n", msg) }
        } else {
            let stdout = if with_usage { format!("{}\n{}", msg, USAGE) } else { format!("{}\n", msg) };
            Self { code: 1, stdout, stderr: String::new() }
        }
    }
}

thread_local! {
    static ACTIVE_JVM_PROPS: RefCell<BTreeMap<String, String>> = const { RefCell::new(BTreeMap::new()) };
}

/// Returns the `-D` JVM-style system properties captured for the current CLI run.
pub fn current_jvm_props() -> BTreeMap<String, String> {
    ACTIVE_JVM_PROPS.with(|p| p.borrow().clone())
}

struct JvmPropsGuard {
    prev: BTreeMap<String, String>,
}
impl JvmPropsGuard {
    fn enter(props: BTreeMap<String, String>) -> Self {
        crate::stdlib::set_jvm_props(props.clone());
        let prev = ACTIVE_JVM_PROPS.with(|p| p.replace(props));
        Self { prev }
    }
}
impl Drop for JvmPropsGuard {
    fn drop(&mut self) {
        let prev = std::mem::take(&mut self.prev);
        crate::stdlib::set_jvm_props(prev.clone());
        ACTIVE_JVM_PROPS.with(|p| *p.borrow_mut() = prev);
    }
}

struct CdotGuard {
    prev: bool,
}
impl CdotGuard {
    fn enter(enabled: bool) -> Self {
        let prev = crate::eval::CDOT.swap(enabled, std::sync::atomic::Ordering::Relaxed);
        Self { prev }
    }
}
impl Drop for CdotGuard {
    fn drop(&mut self) {
        crate::eval::CDOT.store(self.prev, std::sync::atomic::Ordering::Relaxed);
    }
}

struct Tlc219NamesGuard {
    prev: bool,
}
impl Tlc219NamesGuard {
    fn enter(enabled: bool) -> Self {
        let prev = TLC_2_19_NAMES.swap(enabled, std::sync::atomic::Ordering::Relaxed);
        Self { prev }
    }
}
impl Drop for Tlc219NamesGuard {
    fn drop(&mut self) {
        TLC_2_19_NAMES.store(self.prev, std::sync::atomic::Ordering::Relaxed);
    }
}

/// Host wrapper used in `-json` mode so specification `Print`/`PrintT` output is routed to `stderr`
/// and never corrupts the single JSON result object printed on `stdout`.
struct StderrPrintHost(HostRef);

impl Host for StderrPrintHost {
    fn read_file(&self, path: &str) -> Result<Vec<u8>, String> {
        self.0.read_file(path)
    }
    fn write_file(&self, path: &str, data: &[u8]) -> Result<(), String> {
        self.0.write_file(path, data)
    }
    fn append_file(&self, path: &str, data: &[u8]) -> Result<(), String> {
        self.0.append_file(path, data)
    }
    fn exists(&self, path: &str) -> bool {
        self.0.exists(path)
    }
    fn env(&self) -> Vec<(String, String)> {
        self.0.env()
    }
    fn exec(&self, command: &[String], env: Option<&[(String, String)]>) -> Result<(i32, String, String), String> {
        self.0.exec(command, env)
    }
    fn print(&self, s: &str) {
        #[cfg(not(target_arch = "wasm32"))]
        {
            use std::io::Write;
            let err = std::io::stderr();
            let mut l = err.lock();
            let _ = l.write_all(s.as_bytes());
        }
        #[cfg(target_arch = "wasm32")]
        let _ = s;
    }
    fn eprint(&self, s: &str) {
        self.0.eprint(s);
    }
    fn now_ms(&self) -> f64 {
        self.0.now_ms()
    }
    fn cwd(&self) -> String {
        self.0.cwd()
    }
}

/// Parses a `-Dkey=value` or `-Dkey` JVM property argument into `(key, value)`.
pub fn parse_jvm_prop(arg: &str) -> Result<(String, String), String> {
    let Some(rest) = arg.strip_prefix("-D") else {
        return Err(format!("Error: Error: invalid -D property: {}", arg));
    };
    if rest.is_empty() {
        return Err("Error: Error: invalid -D property: missing property name.".to_string());
    }
    match rest.split_once('=') {
        Some((k, v)) if !k.is_empty() => Ok((k.to_string(), v.to_string())),
        Some(_) => Err(format!("Error: Error: invalid -D property: {}", arg)),
        None => Ok((rest.to_string(), String::new())),
    }
}

fn is_unsupported_fail_closed_flag(a: &str) -> bool {
    matches!(
        a,
        "-inv" | "-invlevel" | "-continue" | "-view" | "-dfid" | "-recover" | "-messagesAsErrors" | "-userFile"
    ) || a.eq_ignore_ascii_case("-postCondition")
        || a.eq_ignore_ascii_case("-loadTrace")
}

/// Pre-scans `argv` for `-json` in flag position only, skipping operands consumed by other options.
fn scan_json_flag(argv: &[String]) -> bool {
    let mut i = 0;
    while i < argv.len() {
        let a = argv[i].as_str();
        match a {
            "-json" => return true,
            "-workers" | "-config" | "-lncheck" | "-store" | "-depth" | "-seed" | "-aril" | "-fp" | "-fpbits" | "-fpmem" | "-maxSetSize"
            | "-coverage" | "-checkpoint" | "-metadir" | "-teSpecOutDir" | "-suppressMessages" | "-inv" | "-invlevel" | "-dfid"
            | "-recover" | "-messagesAsErrors" | "-userFile" => {
                i += 1;
            }
            _ if a.eq_ignore_ascii_case("-postCondition") => {
                i += 1;
            }
            _ if a.eq_ignore_ascii_case("-loadTrace") || a.eq_ignore_ascii_case("-dumpTrace") => {
                i += 2;
            }
            "-dump" => {
                if let Some(x) = argv.get(i + 1) {
                    i += 1;
                    let lower = x.to_ascii_lowercase();
                    if !x.starts_with("class,") && (lower == "dot" || lower.starts_with("dot,")) && i + 1 < argv.len() {
                        i += 1;
                    }
                }
            }
            "-simulate" => {
                if argv.get(i + 1).is_some_and(|x| x.contains("stats=") || x.contains("file=") || x.contains("num=") || x.contains("sched")) {
                    i += 1;
                }
            }
            "-debugger" => {
                if argv.get(i + 1).is_some_and(|x| {
                    x.contains("port=") || x.contains("nosuspend") || x.contains("nohalt") || x.contains("suspend") || x.contains("halt")
                }) {
                    i += 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// Parses and validates all `fasttlc` CLI flags and operands.
pub fn parse_cli_args(argv: &[String], initial_props: &BTreeMap<String, String>) -> Result<Opts, CliExit> {
    let json_requested = scan_json_flag(argv);
    let mut spec: Option<String> = None;
    let mut config: Option<String> = None;
    let (mut deadlock, mut tool, mut json, mut strict_sany) = (true, false, false, false);
    let mut dump: Option<Dump> = None;
    let mut dump_trace: Option<String> = None;
    let mut simulate = false;
    let mut workers: usize = 1;
    // EVERYSTATE_LNCHECK_FIRST: the number of expanded states at the first periodic liveness check (test hook)
    let default_lncheck = match std::env::var("EVERYSTATE_LNCHECK_FIRST").ok().and_then(|v| v.parse::<usize>().ok()) {
        Some(first) => LnCheck::Periodic { first },
        None => LnCheck::default(),
    };
    let mut lncheck = default_lncheck;
    let mut sim = crate::simulate::SimArgs::default();
    // -store sqlite:FILE: the database the states are kept in; None = memory
    let mut store_file: Option<String> = None;
    let mut fp_index: Option<i32> = None;
    let mut fp_bits: Option<i32> = None;
    let mut fp_mem: Option<f64> = None;
    let mut max_set_size: Option<i32> = None;
    let mut coverage: Option<i32> = None;
    let mut checkpoint: Option<i32> = None;
    let mut metadir: Option<String> = None;
    let mut jvm_props = initial_props.clone();
    let mut cdot: Option<bool> = jvm_props.get("tlc2.tool.impl.Tool.cdot").map(|s| s == "true");
    let mut warnings: Vec<String> = vec![];

    let mut i = 0;
    while i < argv.len() {
        let a = argv[i].as_str();
        match a {
            "-workers" => {
                i += 1;
                workers = match argv.get(i).map(|s| s.trim()) {
                    Some(s) if s.eq_ignore_ascii_case("auto") => cores(),
                    Some(n) => match n.parse::<i32>() {
                        Ok(n) if n >= 1 => n as usize,
                        Ok(_) => return Err(CliExit::err(json_requested, "Error: Error: at least one worker required.", false)),
                        Err(_) => {
                            return Err(CliExit::err(
                                json_requested,
                                &format!("Error: Error: worker number or 'auto' required. But encountered {}", n),
                                false,
                            ));
                        }
                    },
                    None => return Err(CliExit::err(json_requested, "Error: Error: expect an integer or 'auto' for -workers option.", false)),
                };
            }
            "-config" => {
                i += 1;
                match argv.get(i) {
                    Some(c) if !c.is_empty() => config = Some(c.clone()),
                    _ => return Err(CliExit::err(json_requested, "Error: Error: expect a file name for -config option.", false)),
                }
            }
            "-lncheck" => {
                i += 1;
                match argv.get(i) {
                    None => return Err(CliExit::err(json_requested, "Error: Error: expect a strategy such as final for -lncheck option.", false)),
                    Some(raw) => match raw.to_ascii_lowercase().as_str() {
                        "final" | "seqfinal" => lncheck = LnCheck::Final,
                        "off" => lncheck = LnCheck::Off,
                        "default" | "seq" => lncheck = default_lncheck,
                        other => match other.parse::<usize>() {
                            Ok(n) if n >= 1 => lncheck = LnCheck::Periodic { first: n },
                            _ => {
                                return Err(CliExit::err(
                                    json_requested,
                                    &format!("Error: Error: invalid strategy '{}' for -lncheck option (expected default, final, seqfinal, seq, off, or a positive integer).", raw),
                                    false,
                                ));
                            }
                        },
                    },
                }
            }
            "-store" => {
                i += 1;
                store_file = match argv.get(i).map(|s| s.as_str()) {
                    Some(f) if f.len() > 7 && f.starts_with("sqlite:") && cfg!(feature = "sqlite") => Some(f[7..].to_string()),
                    Some(f) if f.starts_with("sqlite:") && !cfg!(feature = "sqlite") => {
                        return Err(CliExit::err(
                            json_requested,
                            "Error: Error: this build has no SQLite state store (build it with: cargo build --release --features sqlite).",
                            false,
                        ));
                    }
                    _ => return Err(CliExit::err(json_requested, "Error: Error: expect sqlite:FILE for -store option.", false)),
                };
            }
            "-deadlock" => deadlock = false,
            "-strict-sany" | "--strict-sany" => strict_sany = true,
            "-cdot" => cdot = Some(true),
            "-tool" => tool = true,
            "-json" => json = true,
            "-dump" => {
                i += 1;
                let Some(x) = argv.get(i).filter(|s| !s.is_empty()).cloned() else {
                    return Err(CliExit::err(json_requested, "Error: Error: A file name for dumping states required.", false));
                };
                if x.starts_with("class,") {
                    return Err(CliExit::err(json_requested, &format!("Error: Error: unsupported -dump format '{}'.", x), false));
                }
                let lower = x.to_ascii_lowercase();
                if lower == "dot" || lower.starts_with("dot,") {
                    i += 1;
                    let Some(file) = argv.get(i).filter(|s| !s.is_empty()).cloned() else {
                        return Err(CliExit::err(json_requested, "Error: Error: A file name for dumping states required.", false));
                    };
                    dump = Some(Dump { file, dot: true, opts: lower });
                } else {
                    dump = Some(Dump { file: x, dot: false, opts: String::new() });
                }
            }
            _ if a.eq_ignore_ascii_case("-dumpTrace") => {
                let (Some(format), Some(file)) = (argv.get(i + 1), argv.get(i + 2).filter(|f| !f.is_empty())) else {
                    return Err(CliExit::err(json_requested, "Error: Error: A format and a file name for dumping traces required.", false));
                };
                if !format.eq_ignore_ascii_case("json") {
                    return Err(CliExit::err(
                        json_requested,
                        &format!("Error: Error: the -dumpTrace format {} is not supported by fasttlc (expected json).", format),
                        false,
                    ));
                }
                dump_trace = Some(file.clone());
                i += 2;
            }
            "-simulate" | "-generate" | "-depth" | "-seed" | "-aril" => {
                if a == "-simulate" {
                    simulate = true;
                }
                if let Err(e) = sim.parse(argv, &mut i) {
                    return Err(CliExit::err(json_requested, &e, false));
                }
            }
            "-h" | "-help" | "--help" => {
                return Err(CliExit::ok(format!("{}{}", USAGE, crate::pcal::USAGE)));
            }
            "-version" | "--version" => {
                return Err(CliExit::ok(format!("fasttlc {}\n", VERSION)));
            }
            // Verification-semantic and artifact-producing TLC flags not implemented here must fail closed.
            _ if is_unsupported_fail_closed_flag(a) => {
                return Err(CliExit::err(
                    json_requested,
                    &format!("Error: Error: the option {} is not supported by fasttlc.", a),
                    false,
                ));
            }
            // Cosmetic-only trace display option (does not weaken or skip verification)
            "-difftrace" => {
                warnings.push("Warning: the option -difftrace is not supported by fasttlc: traces print every variable in every state.".to_string());
            }
            // Typed compatibility options with Java-TLC-matching operand & range validation
            "-fp" => {
                i += 1;
                let Some(raw) = argv.get(i) else {
                    return Err(CliExit::err(json_requested, "Error: Error: expect an integer for -fp option.", false));
                };
                match raw.parse::<i32>() {
                    Ok(n) if (0..=MAX_FP_INDEX).contains(&n) => fp_index = Some(n),
                    Ok(_) => {
                        return Err(CliExit::err(
                            json_requested,
                            &format!("Error: Error: The number for -fp must be between 0 and {} (inclusive).", MAX_FP_INDEX),
                            false,
                        ));
                    }
                    Err(_) => {
                        return Err(CliExit::err(
                            json_requested,
                            &format!("Error: Error: An integer for -fp required. But encountered {}", raw),
                            false,
                        ));
                    }
                }
            }
            "-fpbits" => {
                i += 1;
                let Some(raw) = argv.get(i) else {
                    return Err(CliExit::err(json_requested, "Error: Error: fpbits required.", false));
                };
                match raw.parse::<i32>() {
                    Ok(n) if (0..=MAX_FP_BITS).contains(&n) => fp_bits = Some(n),
                    Ok(_) => {
                        return Err(CliExit::err(
                            json_requested,
                            &format!("Error: Error: Value in interval [0, {}] for fpbits required. But encountered {}", MAX_FP_BITS, raw),
                            false,
                        ));
                    }
                    Err(_) => {
                        return Err(CliExit::err(
                            json_requested,
                            &format!("Error: Error: An integer for fpbits required. But encountered {}", raw),
                            false,
                        ));
                    }
                }
            }
            "-fpmem" => {
                i += 1;
                let Some(raw) = argv.get(i) else {
                    return Err(CliExit::err(json_requested, "Error: Error: fpset memory size required.", false));
                };
                match raw.parse::<f64>() {
                    Ok(v) if v.is_finite() && v >= 0.0 => fp_mem = Some(v),
                    _ => {
                        return Err(CliExit::err(
                            json_requested,
                            &format!("Error: Error: A non-negative number for fpset memory size/percentage required. But encountered {}", raw),
                            false,
                        ));
                    }
                }
            }
            "-maxSetSize" => {
                i += 1;
                let Some(raw) = argv.get(i) else {
                    return Err(CliExit::err(json_requested, "Error: Error: maxSetSize required.", false));
                };
                match raw.parse::<i32>() {
                    Ok(n) if n >= 1 => max_set_size = Some(n),
                    Ok(_) => {
                        return Err(CliExit::err(
                            json_requested,
                            &format!("Error: Error: Value in interval [1, {}] for maxSetSize required. But encountered {}", i32::MAX, raw),
                            false,
                        ));
                    }
                    Err(_) => {
                        return Err(CliExit::err(
                            json_requested,
                            &format!("Error: Error: An integer for maxSetSize required. But encountered {}", raw),
                            false,
                        ));
                    }
                }
            }
            "-coverage" => {
                i += 1;
                let Some(raw) = argv.get(i) else {
                    return Err(CliExit::err(json_requested, "Error: Error: coverage report interval required.", false));
                };
                match raw.parse::<i32>() {
                    Ok(n) if n >= 0 => coverage = Some(n),
                    Ok(_) => return Err(CliExit::err(json_requested, "Error: Error: expect a nonnegative integer for -coverage option.", false)),
                    Err(_) => {
                        return Err(CliExit::err(
                            json_requested,
                            &format!("Error: Error: An integer for coverage report interval required. But encountered {}", raw),
                            false,
                        ));
                    }
                }
            }
            "-checkpoint" => {
                i += 1;
                let Some(raw) = argv.get(i) else {
                    return Err(CliExit::err(json_requested, "Error: Error: checkpoint interval required.", false));
                };
                match raw.parse::<i32>() {
                    Ok(n) if n >= 0 => checkpoint = Some(n),
                    Ok(_) => return Err(CliExit::err(json_requested, "Error: Error: expect a nonnegative integer for -checkpoint option.", false)),
                    Err(_) => {
                        return Err(CliExit::err(
                            json_requested,
                            &format!("Error: Error: An integer for checkpoint interval required. But encountered {}", raw),
                            false,
                        ));
                    }
                }
            }
            "-metadir" => {
                i += 1;
                match argv.get(i) {
                    Some(d) if !d.is_empty() => metadir = Some(d.clone()),
                    _ => return Err(CliExit::err(json_requested, "Error: Error: need to specify the metadata directory.", false)),
                }
            }
            "-teSpecOutDir" => {
                i += 1;
                if argv.get(i).is_none_or(|d| d.is_empty()) {
                    return Err(CliExit::err(json_requested, "Error: Error: expected a path for -teSpecOutDir option.", false));
                }
            }
            "-suppressMessages" => {
                i += 1;
                let Some(raw) = argv.get(i).filter(|s| !s.is_empty()) else {
                    return Err(CliExit::err(json_requested, "Error: Error: -suppressMessages requires a comma-separated list of message codes.", false));
                };
                for part in raw.split(',') {
                    if part.trim().parse::<i32>().is_err() {
                        return Err(CliExit::err(
                            json_requested,
                            &format!("Error: Error: invalid message code '{}' for -suppressMessages.", part),
                            false,
                        ));
                    }
                }
            }
            // TLC options without an effect on verification semantics here, and Java's own options from the stand-in
            "-cleanup" | "-nowarning" | "-terse" | "-gzip" | "-debug" | "-modelcheck" | "-noGenerateSpecTE" | "-noGenerateSpecTEBin" => {}
            _ if a.eq_ignore_ascii_case("-noTE") || a.eq_ignore_ascii_case("-noTEBin") => {}
            "-debugger" => {
                if argv.get(i + 1).is_some_and(|x| {
                    x.contains("port=") || x.contains("nosuspend") || x.contains("nohalt") || x.contains("suspend") || x.contains("halt")
                }) {
                    i += 1;
                }
            }
            _ if a.starts_with("-D") => {
                let (k, v) = parse_jvm_prop(a).map_err(|m| CliExit::err(json_requested, &m, false))?;
                if k == "tlc2.tool.impl.Tool.cdot" {
                    cdot = Some(v == "true");
                }
                jvm_props.insert(k, v);
            }
            _ if a.starts_with("-X") => {}
            _ if a.starts_with('-') => {
                return Err(CliExit::err(json_requested, &format!("Error: Error: unrecognized option: {}", a), true));
            }
            _ => {
                if let Some(s) = &spec {
                    return Err(CliExit::err(json_requested, &format!("Error: more than one input files: {} and {}", s, a), false));
                }
                spec = Some(a.to_string());
            }
        }
        i += 1;
    }
    if dump.is_some() && simulate {
        return Err(CliExit::err(json_requested, "Error: Error: -dump is not supported with -simulate.", false));
    }
    let Some(spec) = spec else {
        return Err(CliExit::err(json_requested, "Error: Missing input TLA+ module.", true));
    };
    Ok(Opts {
        spec,
        config,
        deadlock,
        tool,
        json,
        strict_sany,
        workers,
        lncheck,
        sim,
        store_file,
        dump,
        dump_trace,
        fp_index,
        fp_bits,
        fp_mem,
        max_set_size,
        coverage,
        checkpoint,
        metadir,
        jvm_props,
        cdot,
        warnings,
    })
}

fn file_resolver_inner(
    host: HostRef,
    dirs: Vec<String>,
    parsed: Rc<RefCell<Vec<String>>>,
    read_err: Option<Rc<RefCell<Option<String>>>>,
) -> SourceResolver {
    Box::new(move |name: &str| {
        for d in &dirs {
            let p = path_join(d, &format!("{}.tla", name));
            if host.exists(&p) {
                match host.read_file(&p) {
                    Ok(bytes) => match String::from_utf8(bytes) {
                        Ok(text) => {
                            parsed.borrow_mut().push(p);
                            return Some(text);
                        }
                        Err(e) => {
                            if let Some(slot) = &read_err {
                                let mut slot = slot.borrow_mut();
                                if slot.is_none() {
                                    *slot = Some(format!("Cannot read source file {}: invalid UTF-8 ({}).", p, e));
                                }
                            }
                            return None;
                        }
                    },
                    Err(e) => {
                        if let Some(slot) = &read_err {
                            let mut slot = slot.borrow_mut();
                            if slot.is_none() {
                                *slot = Some(format!("Cannot read source file {}: {}", p, e));
                            }
                        }
                        return None;
                    }
                }
            }
        }
        crate::bundled::BUNDLED.iter().find(|(n, _)| *n == name).map(|(_, s)| s.to_string())
    })
}

/// Module sources: the spec's directory, then the library paths, then the bundled modules.
pub fn file_resolver(host: HostRef, dirs: Vec<String>, parsed: Rc<RefCell<Vec<String>>>) -> SourceResolver {
    file_resolver_inner(host, dirs, parsed, None)
}

pub fn run_cli(argv: &[String], host: HostRef, library_paths: &[String]) -> i32 {
    run_cli_with_props(argv, host, library_paths, &BTreeMap::new())
}

enum SetupFailure {
    ConfigFile(Box<Fail>),
    ModuleLoad(Box<Fail>),
    Model(Box<Fail>),
}

fn run_cli_with_props(argv: &[String], host: HostRef, library_paths: &[String], initial_props: &BTreeMap<String, String>) -> i32 {
    // `everystate conform ...`: trace conformance (a lone `conform` is still the spec conform.tla)
    if argv.len() > 1 && argv[0] == "conform" {
        let initial_cdot = initial_props.get("tlc2.tool.impl.Tool.cdot").map(|v| v == "true").unwrap_or(false);
        let _cdot_guard = CdotGuard::enter(initial_cdot);
        let _props_guard = JvmPropsGuard::enter(initial_props.clone());
        return crate::conform::run_cli(&argv[1..], host, library_paths);
    }
    if argv.first().map(|a| a == "pcal").unwrap_or(false) {
        // `everystate pcal [options] File`: the PlusCal translator
        return crate::pcal::trans::run(&argv[1..], host);
    }
    let opts = match parse_cli_args(argv, initial_props) {
        Ok(o) => o,
        Err(ex) => {
            if !ex.stdout.is_empty() {
                host.print(&ex.stdout);
            }
            if !ex.stderr.is_empty() {
                #[cfg(not(target_arch = "wasm32"))]
                eprint!("{}", ex.stderr);
            }
            return ex.code;
        }
    };
    let _cdot_guard = CdotGuard::enter(opts.cdot.unwrap_or(false));
    let _props_guard = JvmPropsGuard::enter(opts.jvm_props.clone());
    let _strict_guard = crate::modules::StrictSanyGuard::enter(opts.strict_sany);
    let _json_guard = crate::host::JsonModeGuard::enter(opts.json);
    let Opts { spec, config, deadlock, tool, json, workers, lncheck, sim, mut store_file, dump, dump_trace, warnings, .. } = opts;
    if !json {
        for w in &warnings {
            host.print(&format!("{}\n", w));
        }
    }
    let spec_path = if spec.ends_with(".tla") { spec.clone() } else { format!("{}.tla", spec) };
    let cwd = host.cwd();
    let dir = dirname(&path_resolve(&cwd, &spec_path));
    let root_name = basename(&spec_path, ".tla").to_string();
    let mut cfg_path = config.clone().unwrap_or_else(|| format!("{}.cfg", root_name));
    if !cfg_path.ends_with(".cfg") && !host.exists(&cfg_path) && !host.exists(&path_join(&dir, &cfg_path)) {
        cfg_path.push_str(".cfg");
    }
    if !host.exists(&cfg_path) || config.is_none() {
        let in_dir = path_join(&dir, &cfg_path);
        if host.exists(&in_dir) {
            cfg_path = in_dir;
        }
    }
    let rep = Reporter { tool, host: host.clone(), init_label: RefCell::new(None) };
    let t0 = host.now_ms();
    let parsed: Rc<RefCell<Vec<String>>> = Rc::new(RefCell::new(vec![]));
    let resolve_err: Rc<RefCell<Option<String>>> = Rc::new(RefCell::new(None));
    let mut libs = vec![dir.clone()];
    libs.extend(library_paths.iter().cloned());
    let resolve = file_resolver_inner(host.clone(), libs, parsed.clone(), Some(resolve_err.clone()));
    // -workers N: the worker threads build their own copy of the model from what is read here
    // (simulation runs on one thread, whatever the number of workers asked for)
    let sim = sim.options(json, host.now_ms());
    // -store: a store is read and written by one thread, in state order; simulation keeps no states
    let mut notes: Vec<&str> = vec![];
    if store_file.is_some() && sim.is_some() {
        store_file = None;
        notes.push("Note: -simulate keeps no states, so the state store (-store) is not used.");
    } else if store_file.is_some() && workers > 1 {
        notes.push("Note: with a state store (-store) the search runs on one worker; -workers is not used.");
    }
    let workers = if cfg!(target_arch = "wasm32") || sim.is_some() || store_file.is_some() { 1 } else { workers };
    crate::eval::WORKERS.store(workers, std::sync::atomic::Ordering::Relaxed);
    let sources: Rc<RefCell<Vec<(String, String)>>> = Rc::new(RefCell::new(vec![]));
    let cfg_text: RefCell<String> = RefCell::new(String::new());
    let resolve: SourceResolver = if workers > 1 {
        let sources = sources.clone();
        Box::new(move |name: &str| {
            let text = resolve(name);
            if let Some(t) = &text {
                sources.borrow_mut().push((name.to_string(), t.clone()));
            }
            text
        })
    } else {
        resolve
    };
    let pad = |n: i64| format!("{:02}", n);
    let finish = |code: i32| -> i32 {
        let ms = (host.now_ms() - t0).max(0.0) as i64;
        let s = ms / 1000;
        let dur = if tool {
            format!("{}ms", ms)
        } else if s < 60 {
            format!("{}s", pad(s))
        } else if s < 3600 {
            format!("{}min {}s", pad(s / 60), pad(s % 60))
        } else {
            format!("{}h {}min", pad(s / 3600), pad((s % 3600) / 60))
        };
        if !json {
            rep.msg(2186, 0, &format!("Finished in {} at ({})", dur, rep.now()));
        }
        code
    };
    if !json {
        rep.msg(2262, 0, &format!("TLC2 Version 2.19 of 08 August 2024 (fasttlc {})", VERSION));
        match &sim {
            Some(o) => rep.msg(2188, 0, &format!("Running Random Simulation with seed {} with 1 worker on 1 cores with 0MB heap and 0MB offheap memory (fasttlc {}, Rust).", o.seed, VERSION)),
            None => rep.msg(
                2187,
                0,
                &format!(
                    "Running breadth-first search Model-Checking with fp 0 and seed 0 with {} with 0MB heap and 0MB offheap memory (fasttlc {}, Rust, HashFPSet, MemStateQueue).",
                    if workers > 1 { format!("{} workers on {} cores", workers, cores()) } else { "1 worker on 1 cores".to_string() },
                    VERSION
                ),
            ),
        }
    }
    if !json {
        for n in &notes {
            rep.plain(n);
        }
    }
    // In `-json` mode, route specification `Print`/`PrintT` output to stderr so stdout stays valid JSON.
    let model_host: HostRef = if json { Rc::new(StderrPrintHost(host.clone())) } else { host.clone() };
    let setup: Result<Model, SetupFailure> = (|| {
        if !host.exists(&cfg_path) {
            return Err(SetupFailure::ConfigFile(Box::new(Fail::Tla(TlaError {
                msg: format!("TLC encountered the following error reading the configuration file {}:\nFile not found.", cfg_path),
                loc: None,
                module: None,
                kind: "config",
            }))));
        }
        let bytes = match host.read_file(&cfg_path) {
            Ok(b) => b,
            Err(e) => {
                return Err(SetupFailure::ConfigFile(Box::new(Fail::Tla(TlaError {
                    msg: format!("TLC encountered the following error reading the configuration file {}:\n{}", cfg_path, e),
                    loc: None,
                    module: None,
                    kind: "config",
                }))));
            }
        };
        let text = match String::from_utf8(bytes) {
            Ok(s) => s,
            Err(e) => {
                return Err(SetupFailure::ConfigFile(Box::new(Fail::Tla(TlaError {
                    msg: format!("TLC encountered the following error reading the configuration file {}:\nInvalid UTF-8 ({}).", cfg_path, e),
                    loc: None,
                    module: None,
                    kind: "config",
                }))));
            }
        };
        let cfg = parse_config(&text).map_err(SetupFailure::ConfigFile)?;
        *cfg_text.borrow_mut() = text;
        if !json && tool {
            rep.msg(2220, 0, "Starting SANY...");
        }
        let m = build_model(&root_name, resolve, &cfg, model_host);
        let io_err = resolve_err.borrow_mut().take();
        if !json {
            // like SANY, say so when a PlusCal algorithm or its translation changed since it was translated
            let pcal = crate::pcal::trans::check_translations(&host, &parsed.borrow(), &root_name);
            for (i, p) in parsed.borrow().iter().enumerate() {
                rep.plain(&format!("Parsing file {}", p));
                host.print(&pcal.after_file[i]);
            }
            // (SANY gets as far as the warnings only if every module could be read and parsed)
            if io_err.is_none()
                && !matches!(&m, Err(e) if matches!(&**e, Fail::Tla(t) if t.kind == "parse" || t.msg.starts_with("Cannot find source file")))
            {
                host.print(&pcal.warnings);
            }
        }
        if let Some(msg) = io_err {
            return Err(SetupFailure::ModuleLoad(Box::new(Fail::Tla(TlaError {
                msg,
                loc: None,
                module: None,
                kind: "parse",
            }))));
        }
        let m = m.map_err(SetupFailure::Model)?;
        if !json {
            for name in &m.loader.load_order {
                rep.plain(&format!("Semantic processing of module {}", name));
            }
            if tool {
                rep.msg(2219, 0, "SANY finished.");
            }
        }
        Ok(m)
    })();
    let model = match setup {
        Ok(m) => m,
        Err(sf) => {
            let (e, forced_code) = match sf {
                SetupFailure::ConfigFile(e) => (e, Some(151)),
                SetupFailure::ModuleLoad(e) => (e, Some(150)),
                SetupFailure::Model(e) => (e, None),
            };
            if json {
                let (o, code) = setup_error_json_with_code(&e, forced_code);
                host.print(&format!("{}\n", o));
                return code;
            }
            return match &*e {
                Fail::Tla(t) if t.kind == "config" => {
                    rep.msg(1000, 1, &t.msg);
                    finish(forced_code.unwrap_or_else(|| setup_error_code(t.kind, &t.msg)))
                }
                Fail::Tla(t) => {
                    rep.plain(&t.msg);
                    rep.msg(3002, 1, "Parsing or semantic analysis failed.");
                    finish(forced_code.unwrap_or(150))
                }
                _ => {
                    rep.msg(1000, 1, "internal error during setup");
                    finish(255)
                }
            };
        }
    };
    if !json {
        rep.msg(2185, 0, &format!("Starting... ({})", rep.now()));
    }
    if let Some(o) = &sim {
        let code = crate::simulate::run_cli(&rep, &model, o, deadlock, json, dump_trace.as_deref(), t0);
        return if json { code } else { finish(code) };
    }
    let mut events = CliEvents { rep: &rep, json, first: true };
    let par = par_config(workers, &root_name, cfg_text.take(), sources.take());
    let store = match store_file.as_deref().map(open_store) {
        None => None,
        Some(Ok(s)) => Some(s),
        Some(Err(e)) => {
            let e = Fail::Tla(TlaError { msg: format!("The state store cannot be opened: {}", e), loc: None, module: None, kind: "config" });
            if json {
                host.print(&format!("{}\n", setup_error_json(&e).0));
                return 151;
            }
            if let Fail::Tla(t) = &e {
                rep.msg(1000, 1, &t.msg);
            }
            return finish(151);
        }
    };
    let (res, checker) = model_check(&model, CheckOptions { check_deadlock: deadlock && model.check_deadlock, record_graph: dump.is_some(), lncheck, par, store }, &mut events);
    let first = events.first;
    let mut dump_err: Option<String> = None;
    if let Some(d) = &dump {
        if let Err(e) = write_dump(&model, &checker, d, &host) {
            let msg = format!("Failed to write the state dump: {}", e);
            #[cfg(not(target_arch = "wasm32"))]
            eprintln!("Error: {}", msg);
            dump_err = Some(msg);
        }
    }
    if let Some(e) = dump_trace.and_then(|f| write_trace(&rep, &model, &res, &f, json).err()) {
        dump_err.get_or_insert(e);
    }
    let model_code = exit_of(&res);
    let final_code = if dump_err.is_some() && model_code == 0 { 1 } else { model_code };
    if json {
        let mut line = result_json(&model, &res, false);
        if let Some(err_msg) = &dump_err {
            add_dump_error(&mut line, err_msg);
        }
        host.print(&format!("{}\n", line));
        return final_code;
    }
    if first {
        rep.msg(2189, 0, "Computing initial states...");
    }
    report(&rep, &model, &res, t0);
    finish(final_code)
}

/// ALIAS: the text TLC prints for a trace state when the configuration names an alias
/// (Tool.evalAlias and RecordValue.PrintTLCState).  `Ok(None)`: print the plain state.
/// `Err`: formatting threw, with the Java exception class and message.
fn alias_text(model: &Model, cur: &StateRef, nxt: &StateRef) -> Result<Option<String>, (String, String)> {
    let p = match &model.alias {
        Some(p) => p,
        None => return Ok(None),
    };
    let ev = crate::eval::ev();
    ev.set_state(cur, Some(nxt));
    ev.init_mode.set(false);
    ev.prime_depth.set(0);
    ev.call_depth.set(0);
    ev.n_assigned.set(0);
    let mut fields: Vec<(String, crate::value::Value)> = vec![];
    match ev.eval(p.e, &p.ctx) {
        Ok(crate::value::Value::Record(r)) => {
            // TLC prints the fields in the order of the record constructor, not sorted
            let mut order: Vec<StrId> = vec![];
            if let Some(Sym::Def(d)) = model.root.syms.get(name(&p.name)) {
                if let Some(b) = d.body.get() {
                    if let crate::ast::E::Rec(fs, _) = &b.e {
                        order = fs.iter().map(|f| f.0).collect();
                    }
                }
            }
            for id in order.iter().chain(r.names.iter()) {
                let k = str_of(*id).to_string();
                if fields.iter().any(|f| f.0 == k) {
                    continue;
                }
                if let Some(v) = r.get(*id) {
                    fields.push((k, v.clone()));
                }
            }
        }
        Ok(_) => return Ok(None),
        Err(e) => match *e {
            crate::intern::Fail::Tla(t) => {
                for (i, v) in model.vars.iter().enumerate() {
                    fields.push((v.name.to_string(), cur.get(i)));
                }
                fields.push(("_ALIASEvalError".into(), crate::value::Value::Str(str_id(&t.msg))));
            }
            _ => return Ok(None),
        },
    }
    let fi = fields.iter().position(|f| f.0 == "_format");
    let format = match fi {
        Some(i) => match &fields[i].1 {
            crate::value::Value::Str(s) => str_of(*s).to_string(),
            _ => return Err(("java.lang.ClassCastException".into(), "the _format field of an ALIAS must be a string".into())),
        },
        None => (if fields.len() == 1 { "%s = %s\n" } else { "/\\ %s = %s\n" }).to_string(),
    };
    let mut out = String::new();
    for (i, (k, v)) in fields.iter().enumerate() {
        if Some(i) == fi {
            continue;
        }
        match crate::community::java_format(&format, &[k.clone(), ppr(&fmt(v))]) {
            Ok(t) => out += &t,
            Err(_) => {
                // a conversion other than %s applied to a string argument
                let c: Vec<char> = format.chars().collect();
                let mut j = 0;
                while j < c.len() {
                    if c[j] == '%' {
                        j += 1;
                        while j < c.len() && !c[j].is_ascii_alphabetic() && c[j] != '%' {
                            j += 1;
                        }
                        if j < c.len() && !"sSn%".contains(c[j]) {
                            return Err(("java.util.IllegalFormatConversionException".into(), format!("{} != java.lang.String", c[j])));
                        }
                    }
                    j += 1;
                }
                return Err(("java.util.MissingFormatArgumentException".into(), format!("Format specifier in '{}'", format)));
            }
        }
    }
    Ok(Some(out))
}

fn print_trace(rep: &Reporter, model: &Model, res: &CheckResult) {
    if let Some(tr) = &res.trace {
        let init_label = rep.init_label.borrow();
        for (i, t) in tr.iter().enumerate() {
            let label = match (&*init_label, i) {
                (Some(l), 0) => l.clone(),
                _ => action_label(if i == 0 { None } else { t.action.map(|a| &model.actions[a]) }),
            };
            // the successor used for primed variables in an ALIAS: the next trace state, the state the
            // lasso returns to, or the state itself
            let nxt = match tr.get(i + 1) {
                Some(n) => &n.state,
                None => match res.loop_to {
                    Some(l) if l >= 0 && (l as usize) < tr.len() => &tr[l as usize].state,
                    _ => &t.state,
                },
            };
            // (TLCGet("level") in an ALIAS is the position of the state in the trace, as in TLC)
            let level = model.ev.stats.level.replace(i as i64 + 1);
            let alias = alias_text(model, &t.state, nxt);
            model.ev.stats.level.set(level);
            let text = match alias {
                Ok(Some(x)) => x,
                Ok(None) => state_text(model, &t.state),
                Err((class, m)) => {
                    rep.msg(
                        1000,
                        1,
                        &format!("TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a {}\n: {}", class, m),
                    );
                    return;
                }
            };
            rep.msg(2217, 4, &format!("{}: {}\n{}", i + 1, label, text));
        }
    }
}

fn exp1(p: f64) -> String {
    // Number.prototype.toExponential(1), with Java's exponent format
    if p == 0.0 {
        return "0.0".into();
    }
    let s = format!("{:.1e}", p);
    s.replace('e', "E")
}

pub(crate) fn report(rep: &Reporter, model: &Model, res: &CheckResult, t0: f64) {
    let progress_line = || {
        let mins = ((rep.host.now_ms() - t0) / 60000.0).max(1e-6);
        rep.msg(
            2200,
            0,
            &format!(
                "Progress({}) at {}: {} states generated ({} s/min), {} distinct states found ({} ds/min), {} states left on queue.",
                res.depth,
                rep.now(),
                commas(res.generated as f64),
                commas(res.generated as f64 / mins),
                commas(res.distinct as f64),
                commas(res.distinct as f64 / mins),
                commas(res.queue as f64)
            ),
        );
    };
    let summary = || {
        if rep.tool {
            progress_line();
        }
        rep.msg(2199, 0, &format!("{} states generated, {} distinct states found, {} states left on queue.", res.generated, res.distinct, res.queue));
        rep.msg(2194, 0, &format!("The depth of the complete state graph search is {}.", res.depth));
        if let Some(o) = &res.outdegree {
            if res.status == "ok" || (rep.tool && !res.finite) {
                rep.msg(
                    2268,
                    0,
                    &format!("The average outdegree of the complete state graph is {} (minimum is {}, the maximum {} and the 95th percentile is {}).", o.avg, o.min, o.max, o.p95),
                );
            }
        }
    };
    let first_state = || res.trace.as_ref().map(|t| state_text(model, &t[0].state)).unwrap_or_default();
    let name = res.name.as_deref().unwrap_or("undefined");
    match res.status {
        "ok" => {
            let p = res.distinct as f64 * ((res.generated as f64 - res.distinct as f64) / 18446744073709551616.0);
            rep.msg(
                2193,
                0,
                &format!(
                    "Model checking completed. No error has been found.\n  Estimates of the probability that TLC did not check all reachable states\n  because two distinct states had the same fingerprint:\n  calculated (optimistic):  val = {}",
                    exp1(p)
                ),
            );
            summary();
            return;
        }
        "assumption" => {
            rep.msg(2104, 1, res.message.as_deref().unwrap_or(""));
            return;
        }
        "invariant-init" => {
            rep.msg(2107, 1, &format!("Invariant {} is violated by the initial state:\n{}", name, first_state()));
            return;
        }
        "implied-init" => {
            rep.msg(2108, 1, &format!("Property {} is violated by the initial state:\n{}", name, first_state()));
            return;
        }
        "invariant" => rep.msg(2110, 1, &format!("Invariant {} is violated.", name)),
        "action-property" => rep.msg(2112, 1, &format!("Action property {} is violated.", name)),
        "deadlock" => rep.msg(2114, 1, "Deadlock reached."),
        "liveness" => {
            rep.msg(2116, 1, "Temporal properties were violated.\n");
            rep.msg(2264, 1, "The following behavior constitutes a counter-example:\n");
            print_trace(rep, model, res);
            if res.finite {
                // found during the search: the behaviour ends in its last state (TLC prints no stuttering line)
                summary();
                return;
            }
            let n = res.trace.as_ref().map_or(0, |t| t.len());
            let la = action_label(res.loop_action.map(|a| &model.actions[a]));
            match res.loop_to {
                Some(l) if l >= 0 => {
                    if rep.tool {
                        rep.msg(2122, 4, &format!("{}: Back to state: {}\n", l + 1, la));
                    } else {
                        rep.host.print(&format!("Back to state {}: {}\n\n", l + 1, la));
                    }
                }
                _ => rep.msg(2218, 4, &format!("{}: Stuttering", n + 1)),
            }
            if rep.init_label.borrow().is_some() {
                return; // simulation prints its own statistics
            }
            rep.msg(2267, 0, &format!("Finished checking temporal properties in 00s at {}", rep.now()));
            if rep.tool {
                progress_line();
            }
            rep.msg(2199, 0, &format!("{} states generated, {} distinct states found, {} states left on queue.", res.generated, res.distinct, res.queue));
            return;
        }
        "incomplete" => rep.msg(2109, 1, &format!("{}\n", res.message.as_deref().unwrap_or(""))),
        _ => {
            let m = res.message.as_deref().unwrap_or("unknown error");
            if let Some(code) = res.code {
                rep.msg(code, 1, m);
            } else {
                if let Some(tr) = &res.trace {
                    if tr.len() == 1 && tr[0].id == -1 && tr[0].action.is_none() {
                        rep.msg(2102, 1, &format!("{}\nWhile working on the initial state:\n{}", m, state_text(model, &tr[0].state)));
                        if res.print_summary {
                            summary();
                        }
                        return;
                    }
                }
                rep.msg(
                    1000,
                    1,
                    &format!("TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a java.lang.RuntimeException\n: {}", m),
                );
            }
        }
    }
    if res.trace.as_ref().is_some_and(|t| !t.is_empty()) {
        rep.msg(2121, 1, "The behavior up to this point is:");
        print_trace(rep, model, res);
    }
    if let Some(a) = &res.also {
        rep.msg(2116, 1, "Temporal properties were violated.\n");
        rep.msg(2264, 1, "The following behavior constitutes a counter-example:\n");
        print_trace(rep, model, a);
    }
    if let Some(cs) = &res.call_stack {
        rep.msg(2103, 1, &format!("The error occurred when TLC was evaluating the nested\nexpressions at the following positions:\n{}", cs));
    }
    if res.print_summary {
        summary();
    }
}

/// Adds the field `dumpError` to a JSON result object.
pub(crate) fn add_dump_error(line: &mut String, msg: &str) {
    if line.ends_with('}') {
        line.pop();
        line.push_str(",\"dumpError\":");
        json_str(msg, line);
        line.push('}');
    }
}

/// `-dumpTrace json FILE`: writes `[counterexample |-> CounterExample, vars |-> ...]` as TLC's module
/// _JsonTrace does. Like TLC, no file is written without a counterexample or after an evaluation error.
pub(crate) fn write_trace(rep: &Reporter, model: &Model, res: &CheckResult, file: &str, json: bool) -> Result<(), String> {
    use crate::value::{make_record, mk_set, Value};
    let has_trace = res.trace.as_ref().is_some_and(|t| !t.is_empty());
    if !has_trace || res.status == "error" {
        return Ok(());
    }
    let ce = crate::liveness::build_counterexample(model, res);
    let mut vars: Vec<Value> = vec![];
    if let Value::Record(r) = &ce {
        if let Some(Value::Set(states)) = r.get(str_id("state")) {
            for s in states.elems().map_err(|e| crate::liveness::describe(&e))? {
                if let Value::Tuple(t) = s {
                    if let Value::Record(st) = &t[1] {
                        vars.extend(st.names.iter().map(|n| Value::Str(*n)));
                    }
                }
            }
        }
    }
    let written = mk_set(vars)
        .and_then(|vars| crate::community::to_json(model.ev, &make_record(&[str_id("counterexample"), str_id("vars")], vec![ce, vars])))
        .map_err(|e| crate::liveness::describe(&e))
        .and_then(|text| rep.host.write_file(file, text.as_bytes()));
    match written {
        Ok(()) => {
            if !json {
                rep.plain(&format!("\"CounterExample written: {}\"", file));
            }
            Ok(())
        }
        Err(e) => {
            let msg = format!("Failed to write the counterexample: {}", e);
            #[cfg(not(target_arch = "wasm32"))]
            eprintln!("Error: {}", msg);
            Err(msg)
        }
    }
}

fn write_dump(model: &Model, checker: &Checker, dump: &Dump, host: &HostRef) -> Result<(), String> {
    // (one state at a time: with a state store they are not in memory)
    let n = checker.state_count();
    if !dump.dot {
        let mut out = String::new();
        for i in 0..n {
            out += &format!("State {}:\n{}\n", i + 1, state_text(model, &checker.state_at(i)));
        }
        let file = if dump.file.ends_with(".dump") { dump.file.clone() } else { format!("{}.dump", dump.file) };
        return host.write_file(&file, out.as_bytes());
    }
    let labels = dump.opts.contains("actionlabels");
    let esc = |s: &str| -> String { s.replace('\\', "\\\\").replace('"', "\\\"").trim().replace('\n', "\\n") };
    let mut ids: Vec<String> = Vec::with_capacity(n);
    for i in 0..n {
        ids.push((crate::tshash::fingerprint(checker, &checker.state_at(i)).map_err(|_| "cannot fingerprint a state".to_string())?).to_string());
    }
    let mut lines: Vec<String> = vec!["strict digraph DiskGraph {".into(), "nodesep=0.35;".into(), "subgraph cluster_graph {".into(), "color=\"white\";".into()];
    // ranks: level -> state ids in insertion order
    let mut ranks: Vec<(u32, Vec<usize>)> = vec![];
    let rank = |i: usize, ranks: &mut Vec<(u32, Vec<usize>)>| {
        let l = checker.level_of(i);
        match ranks.iter_mut().find(|r| r.0 == l) {
            Some(r) => {
                if !r.1.contains(&i) {
                    r.1.push(i);
                }
            }
            None => ranks.push((l, vec![i])),
        }
    };
    let mut written = vec![false; n];
    for &i in &checker.inits {
        let i = i as usize;
        lines.push(format!("{} [label=\"{}\",style = filled]", ids[i], esc(&state_text(model, &checker.state_at(i)))));
        written[i] = true;
        rank(i, &mut ranks);
    }
    for s in 0..n {
        let empty: Vec<u32> = vec![];
        let (su, sa) = (checker.succ.get(s).unwrap_or(&empty), checker.succ_act.get(s).unwrap_or(&empty));
        for j in 0..su.len() {
            let t = su[j] as usize;
            let a = &model.actions[sa[j] as usize];
            lines.push(format!("{} -> {} [label=\"{}\",color=\"black\",fontcolor=\"black\"];", ids[s], ids[t], if labels { esc(&format!("{}{}", a.name, action_args(a))) } else { String::new() }));
            rank(s, &mut ranks);
            if !written[t] {
                written[t] = true;
                lines.push(format!("{} [label=\"{}\"];", ids[t], esc(&state_text(model, &checker.state_at(t)))));
            }
        }
    }
    ranks.sort_by_key(|r| r.0);
    for (_, set) in &ranks {
        lines.push(format!("{{rank = same; {}}}", set.iter().map(|i| format!("{};", ids[*i])).collect::<String>()));
    }
    lines.push("}".into());
    lines.push("}".into());
    let file = if dump.file.ends_with(".dot") { dump.file.clone() } else { format!("{}.dot", dump.file) };
    host.write_file(&file, (lines.join("\n") + "\n").as_bytes())
}

/// Emulates `java ... tla2sany.xml.XMLExporter [-o] [-I dir] SPEC`: a minimal XML description of the
/// root module (variables, definitions and their levels), enough for tools that only need the symbol table.
pub fn run_xml_exporter(argv: &[String], host: HostRef, library_paths: &[String], quiet: bool) -> i32 {
    let mut specs: Vec<String> = vec![];
    let mut libs: Vec<String> = vec![];
    let mut strict_sany = false;
    let mut i = 0;
    while i < argv.len() {
        if argv[i] == "-I" {
            i += 1;
            if let Some(d) = argv.get(i) {
                libs.push(d.clone());
            }
        } else if matches!(argv[i].as_str(), "-strict-sany" | "--strict-sany") {
            strict_sany = true;
        } else if quiet && matches!(argv[i].as_str(), "-suppressMessages" | "-messagesAsErrors") {
            i += 1;
        } else if !argv[i].starts_with('-') {
            specs.push(argv[i].clone());
        }
        i += 1;
    }
    if specs.is_empty() {
        host.print(if quiet { "At least 1 filename is required.\nTry 'SANY -help' for more information.\n" } else { "Usage: XMLExporter [-o] [-I dir] SPEC\n" });
        return 1;
    }
    let _strict_guard = crate::modules::StrictSanyGuard::enter(strict_sany);
    // SANY (`quiet`: no XML) checks every file it is given, in order, and stops at the first with an error
    let first = if quiet { 0 } else { specs.len() - 1 };
    for spec in &specs[first..] {
        let code = xml_export(spec, &host, &libs, library_paths, quiet);
        if code != 0 {
            return code;
        }
    }
    0
}

fn xml_export(spec: &str, host: &HostRef, libs: &[String], library_paths: &[String], quiet: bool) -> i32 {
    let spec_path = if spec.ends_with(".tla") { spec.to_string() } else { format!("{}.tla", spec) };
    let dir = dirname(&path_resolve(&host.cwd(), &spec_path));
    let root_name = basename(&spec_path, ".tla").to_string();
    let mut dirs = vec![dir];
    dirs.extend(libs.iter().cloned());
    dirs.extend(library_paths.iter().cloned());
    let resolve_err: Rc<RefCell<Option<String>>> = Rc::new(RefCell::new(None));
    let resolve = file_resolver_inner(host.clone(), dirs, Rc::new(RefCell::new(vec![])), Some(resolve_err.clone()));
    let mut loader = Loader::new(resolve, build_stdlib());
    loader.globals = global_defs();
    let loaded = loader.load(name(&root_name), None);
    let loaded = match resolve_err.borrow_mut().take() {
        Some(msg) => err("parse", msg),
        None => loaded,
    };
    match loaded {
        Ok(root) => {
            let esc = |t: &str| t.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;");
            let mut uid = 1;
            let mut entries = String::new();
            let mut refs = String::new();
            for v in &root.vars {
                uid += 1;
                refs += &format!("<OpDeclNodeRef><UID>{}</UID></OpDeclNodeRef>", uid);
                entries += &format!("<entry><UID>{}</UID><OpDeclNode><level>1</level><uniquename>{}</uniquename><arity>0</arity><kind>3</kind></OpDeclNode></entry>", uid, esc(&v.name.to_string()));
            }
            for c in &root.consts {
                uid += 1;
                refs += &format!("<OpDeclNodeRef><UID>{}</UID></OpDeclNodeRef>", uid);
                entries += &format!("<entry><UID>{}</UID><OpDeclNode><level>0</level><uniquename>{}</uniquename><arity>{}</arity><kind>2</kind></OpDeclNode></entry>", uid, esc(&c.name.to_string()), c.arity);
            }
            for (nm, sym) in &root.syms.items {
                if let Sym::Def(d) = sym {
                    if d.builtin.get().is_some() {
                        continue;
                    }
                    uid += 1;
                    refs += &format!("<UserDefinedOpKindRef><UID>{}</UID></UserDefinedOpKindRef>", uid);
                    entries += &format!(
                        "<entry><UID>{}</UID><UserDefinedOpKind><level>{}</level><uniquename>{}</uniquename><arity>{}</arity></UserDefinedOpKind></entry>",
                        uid,
                        def_level(d),
                        esc(&nm.to_string()),
                        d.params.len()
                    );
                }
            }
            if quiet {
                return 0;
            }
            host.print(&format!(
                "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<modules><RootModule>{}</RootModule><context><entry><UID>1</UID><ModuleNode><uniquename>{}</uniquename>{}</ModuleNode></entry>{}</context></modules>\n",
                esc(&root_name),
                esc(&root_name),
                refs,
                entries
            ));
            0
        }
        Err(e) => {
            let msg = match &*e {
                Fail::Tla(t) => t.msg.clone(),
                _ => "error".to_string(),
            };
            host.print(&format!("{}\n*** Errors: 1\n", msg));
            1
        }
    }
}

/// Emulates the `java` command line of the TLA+ tools, so that scripts which shell out to
/// `java -cp tla2tools.jar tlc2.TLC ...` can run on fasttlc unchanged.
pub fn run_java_shim(argv: &[String], host: HostRef) -> i32 {
    let _names_guard = Tlc219NamesGuard::enter(true);
    let mut libs: Vec<String> = vec![];
    let mut shim_props: BTreeMap<String, String> = BTreeMap::new();
    let mut i = 0;
    while i < argv.len() {
        let a = &argv[i];
        if a.starts_with("-D") {
            let (k, v) = match parse_jvm_prop(a) {
                Ok(kv) => kv,
                Err(msg) => {
                    host.print(&format!("{}\n", msg));
                    return 1;
                }
            };
            if k == "TLA-Library" {
                libs.extend(v.split([':', ';']).filter(|x| !x.is_empty()).map(|x| x.to_string()));
            }
            shim_props.insert(k, v);
        } else if a == "-cp" || a == "-classpath" || a == "-jar" {
            i += 1;
            if i >= argv.len() {
                host.print(&format!("Error: Error: missing argument for {}\n", a));
                return 1;
            }
        } else if a == "-version" || a == "--version" {
            // what a tool asks before it runs a jar: Java answers -version on stderr, --version on stdout
            let line = format!("openjdk version \"21\" (fasttlc {} standing in for java)\n", env!("CARGO_PKG_VERSION"));
            if a == "-version" {
                eprint!("{}", line);
            } else {
                host.print(&line);
            }
            return 0;
        } else if !a.starts_with('-') {
            break;
        }
        i += 1;
    }
    let main = argv.get(i).map(|s| s.as_str());
    let rest: &[String] = if i < argv.len() { &argv[(i + 1).min(argv.len())..] } else { &[] };
    match main {
        Some("tlc2.TLC") => run_cli_with_props(rest, host, &libs, &shim_props),
        Some("tla2sany.xml.XMLExporter") => run_xml_exporter(rest, host, &libs, false),
        Some("tla2sany.SANY") => run_xml_exporter(rest, host, &libs, true),
        Some("pcal.trans") => crate::pcal::trans::run(rest, host),
        _ => {
            host.print(&format!("fasttlc java shim: unsupported main class {}\n", main.unwrap_or("(none)")));
            1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    struct PropCaptureHost {
        files: HashMap<String, Vec<u8>>,
        seen_props: RefCell<BTreeMap<String, String>>,
        out: RefCell<String>,
    }

    impl Host for PropCaptureHost {
        fn read_file(&self, path: &str) -> Result<Vec<u8>, String> {
            *self.seen_props.borrow_mut() = current_jvm_props();
            self.files.get(path).cloned().ok_or_else(|| format!("missing {path}"))
        }
        fn write_file(&self, _: &str, _: &[u8]) -> Result<(), String> {
            Err("ro".into())
        }
        fn append_file(&self, _: &str, _: &[u8]) -> Result<(), String> {
            Err("ro".into())
        }
        fn exists(&self, path: &str) -> bool {
            self.files.contains_key(path)
        }
        fn env(&self) -> Vec<(String, String)> {
            vec![]
        }
        fn exec(&self, _: &[String], _: Option<&[(String, String)]>) -> Result<(i32, String, String), String> {
            Err("no exec".into())
        }
        fn print(&self, s: &str) {
            self.out.borrow_mut().push_str(s);
        }
        fn now_ms(&self) -> f64 {
            0.0
        }
    }

    #[test]
    fn ec_exit_code_matches_java_tlc_table() {
        assert_eq!(ec_exit_code(0), Some(0));
        for c in [2103, 2109, 2115, 2147] {
            assert_eq!(ec_exit_code(c), Some(75), "EC {c}");
        }
        for c in [2104, 2105, 2404, 2405, 2780] {
            assert_eq!(ec_exit_code(c), Some(10), "EC {c}");
        }
        for c in [2107, 2110] {
            assert_eq!(ec_exit_code(c), Some(12), "EC {c}");
        }
        for c in [2108, 2112, 2113, 2116] {
            assert_eq!(ec_exit_code(c), Some(13), "EC {c}");
        }
        for c in [2111, 2146] {
            assert_eq!(ec_exit_code(c), Some(76), "EC {c}");
        }
        assert_eq!(ec_exit_code(2114), Some(11));
        assert_eq!(ec_exit_code(2132), Some(14));
        assert_eq!(ec_exit_code(2253), Some(77));
        for c in [2171, 3002] {
            assert_eq!(ec_exit_code(c), Some(150), "EC {c}");
        }
        for c in [2222, 2245, 2272, 2281, 5001, 5007] {
            assert_eq!(ec_exit_code(c), Some(151), "EC {c}");
        }
        for c in [2118, 2256] {
            assert_eq!(ec_exit_code(c), Some(255), "EC {c}");
        }
        assert_eq!(ec_exit_code(9999), None);
    }

    #[test]
    fn java_shim_forwards_d_properties_to_active_run() {
        let mut files = HashMap::new();
        files.insert("/M.tla".into(), b"---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n".to_vec());
        files.insert("/M.cfg".into(), b"INIT Init\nNEXT Next\n".to_vec());
        let host = Rc::new(PropCaptureHost {
            files,
            seen_props: RefCell::new(BTreeMap::new()),
            out: RefCell::new(String::new()),
        });
        let argv: Vec<String> = ["-Dalpha=1", "-Dbeta", "-cp", "tla2tools.jar", "tlc2.TLC", "-Dalpha=2", "-Dgamma=x=y", "-json", "/M.tla"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let rc = run_java_shim(&argv, host.clone());
        assert_eq!(rc, 0, "out={}", host.out.borrow());
        let seen = host.seen_props.borrow();
        assert_eq!(seen.get("alpha").map(String::as_str), Some("2"));
        assert_eq!(seen.get("beta").map(String::as_str), Some(""));
        assert_eq!(seen.get("gamma").map(String::as_str), Some("x=y"));
        // Guard restores empty map after run exits.
        assert!(current_jvm_props().is_empty());
    }
}
