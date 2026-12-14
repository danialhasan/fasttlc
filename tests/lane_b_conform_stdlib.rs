use fasttlc::cfg::parse_config;
use fasttlc::checker::{CheckOptions, CheckResult, LnCheck, NoEvents};
use fasttlc::cli::result_json;
use fasttlc::conform::{check_trace, parse_json, run_cli as conform_run_cli, ConformOptions, Json, EXIT_MISMATCH, EXIT_TRACE_ERROR};
use fasttlc::host::{Host, HostRef, JsonModeGuard};
use fasttlc::liveness::model_check;
use fasttlc::model::{build_model, Model};
use fasttlc::stdlib::{clear_jvm_props, parse_jvm_prop_arg, set_jvm_props};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;
use std::sync::Mutex;

/// Serializes tests that mutate process-global `-D` properties or JSON output mode.
static GLOBAL_LOCK: Mutex<()> = Mutex::new(());

/// In-memory Host capturing stdout (`print`) and stderr (`eprint`) separately.
#[derive(Default)]
struct CaptureHost {
    files: RefCell<HashMap<String, Vec<u8>>>,
    dirs: RefCell<Vec<String>>,
    stdout: RefCell<String>,
    stderr: RefCell<String>,
}

impl CaptureHost {
    fn new() -> Rc<Self> {
        Rc::new(Self::default())
    }
    fn add_file(&self, path: &str, content: impl Into<Vec<u8>>) {
        self.files.borrow_mut().insert(path.to_string(), content.into());
    }
    fn add_dir(&self, path: &str) {
        self.dirs.borrow_mut().push(path.to_string());
    }
    fn stdout(&self) -> String {
        self.stdout.borrow().clone()
    }
    fn stderr(&self) -> String {
        self.stderr.borrow().clone()
    }
}

impl Host for CaptureHost {
    fn read_file(&self, path: &str) -> Result<Vec<u8>, String> {
        if self.dirs.borrow().iter().any(|d| d == path) {
            return Err(format!("{} (Is a directory)", path));
        }
        self.files
            .borrow()
            .get(path)
            .cloned()
            .ok_or_else(|| format!("{} (No such file or directory)", path))
    }
    fn write_file(&self, path: &str, data: &[u8]) -> Result<(), String> {
        self.files.borrow_mut().insert(path.to_string(), data.to_vec());
        Ok(())
    }
    fn append_file(&self, path: &str, data: &[u8]) -> Result<(), String> {
        self.files.borrow_mut().entry(path.to_string()).or_default().extend_from_slice(data);
        Ok(())
    }
    fn exists(&self, path: &str) -> bool {
        self.files.borrow().contains_key(path) || self.dirs.borrow().iter().any(|d| d == path)
    }
    fn env(&self) -> Vec<(String, String)> {
        vec![]
    }
    fn exec(&self, _: &[String], _: Option<&[(String, String)]>) -> Result<(i32, String, String), String> {
        Err("exec disabled in test host".into())
    }
    fn print(&self, s: &str) {
        self.stdout.borrow_mut().push_str(s);
    }
    fn eprint(&self, s: &str) {
        self.stderr.borrow_mut().push_str(s);
    }
    fn now_ms(&self) -> f64 {
        0.0
    }
    fn cwd(&self) -> String {
        "/".to_string()
    }
}

fn build_in_memory(tla: &str, cfg_src: &str, host: HostRef) -> Model {
    let cfg = parse_config(cfg_src).expect("valid config");
    let src = tla.to_string();
    build_model(
        "M",
        Box::new(move |name: &str| {
            if name == "M" {
                Some(src.clone())
            } else {
                fasttlc::bundled::BUNDLED
                    .iter()
                    .find(|(k, _)| *k == name)
                    .map(|(_, v)| (*v).to_string())
            }
        }),
        &cfg,
        host,
    )
    .expect("valid model")
}

fn check_in_memory(tla: &str, cfg_src: &str, host: HostRef) -> CheckResult {
    let model = build_in_memory(tla, cfg_src, host);
    let opts = CheckOptions {
        check_deadlock: model.check_deadlock,
        record_graph: false,
        lncheck: LnCheck::Final,
        par: None,
        store: None,
    };
    let (res, _) = model_check(&model, opts, &mut NoEvents);
    res
}

// -----------------------------------------------------------------------------
// F-03: Exact-state bucket dedup in `conform` (no hash-collision collapse)
// -----------------------------------------------------------------------------

#[test]
fn f03_conform_preserves_colliding_set_and_tuple_states() {
    let host = CaptureHost::new();
    // Exact collision pair {121, 137} vs {32, 222} in initial states and successors.
    let tla = r#"
---- MODULE M ----
EXTENDS TLC
CONSTANTS A, B
VARIABLE owner

Pool == {A, B}
Init == (\E p \in Pool : owner = p) \/ (owner = A)
Next == owner' \in {A, B}
====
"#;
    let cfg = r#"
CONSTANTS
    A = {121, 137}
    B = {32, 222}
    Pool = {{32, 222}}
INIT Init
NEXT Next
"#;
    let model = build_in_memory(tla, cfg, host.clone());

    let rep_a = check_trace(&model, "{\"state\":{\"owner\":[121,137]}}\n", &ConformOptions::default());
    assert_eq!(rep_a.status, "conforms", "colliding initial state A must not be discarded: {}", rep_a.message);
    assert_eq!(rep_a.exit_code(), 0);

    let rep_b = check_trace(&model, "{\"state\":{\"owner\":[32,222]}}\n", &ConformOptions::default());
    assert_eq!(rep_b.status, "conforms", "initial state B must conform: {}", rep_b.message);

    // Transition between the two colliding states (tests successor dedup too).
    let rep_step = check_trace(
        &model,
        "{\"state\":{\"owner\":[32,222]}}\n{\"state\":{\"owner\":[121,137]}}\n",
        &ConformOptions::default(),
    );
    assert_eq!(rep_step.status, "conforms", "colliding successor A must not be collapsed into B: {}", rep_step.message);

    // Independent tuple collision pair <<43, 270>> vs <<211, 326>>.
    let tla_tup = r#"
---- MODULE M ----
VARIABLE t
Init == t \in {<<43, 270>>, <<211, 326>>}
Next == t' \in {<<43, 270>>, <<211, 326>>}
====
"#;
    let model_tup = build_in_memory(tla_tup, "INIT Init\nNEXT Next\n", host);
    let rep_t1 = check_trace(
        &model_tup,
        "{\"state\":{\"t\":[43,270]}}\n{\"state\":{\"t\":[211,326]}}\n",
        &ConformOptions::default(),
    );
    assert_eq!(rep_t1.status, "conforms", "colliding tuple states must remain distinct: {}", rep_t1.message);
    let rep_t2 = check_trace(
        &model_tup,
        "{\"state\":{\"t\":[211,326]}}\n{\"state\":{\"t\":[43,270]}}\n",
        &ConformOptions::default(),
    );
    assert_eq!(rep_t2.status, "conforms");
}

// -----------------------------------------------------------------------------
// F-07: `conform` propagates .cfg I/O and UTF-8 errors (never falls back to empty)
// -----------------------------------------------------------------------------

#[test]
fn f07_conform_propagates_cfg_io_and_utf8_errors() {
    let _g = GLOBAL_LOCK.lock().unwrap();
    let host = CaptureHost::new();
    host.add_file(
        "/M.tla",
        "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
    );
    host.add_file("/trace.jsonl", "{\"state\":{\"x\":0}}\n");
    host.add_dir("/cfgdir");
    host.add_file("/bad_utf8.cfg", vec![0xFF, 0xFE, 0x00]);
    host.add_file("/good.cfg", "INIT Init\nNEXT Next\n");
    host.add_file("/bad_utf8.jsonl", vec![0xFF, 0xFE]);

    // Directory passed as -config must fail with exit 151 (config error), not 0.
    let code_dir = conform_run_cli(
        &["-json", "-config", "/cfgdir", "-trace", "/trace.jsonl", "/M.tla"]
            .into_iter()
            .map(String::from)
            .collect::<Vec<_>>(),
        host.clone(),
        &[],
    );
    assert_eq!(code_dir, 151, "directory -config must fail closed with 151; stdout={}", host.stdout());

    // Invalid UTF-8 in .cfg must fail with exit 151.
    let code_utf8 = conform_run_cli(
        &["-json", "-config", "/bad_utf8.cfg", "-trace", "/trace.jsonl", "/M.tla"]
            .into_iter()
            .map(String::from)
            .collect::<Vec<_>>(),
        host.clone(),
        &[],
    );
    assert_eq!(code_utf8, 151, "invalid UTF-8 cfg must fail with 151");

    // Invalid UTF-8 in trace must fail with EXIT_TRACE_ERROR (21).
    let code_trace_utf8 = conform_run_cli(
        &["-json", "-config", "/good.cfg", "-trace", "/bad_utf8.jsonl", "/M.tla"]
            .into_iter()
            .map(String::from)
            .collect::<Vec<_>>(),
        host.clone(),
        &[],
    );
    assert_eq!(code_trace_utf8, EXIT_TRACE_ERROR);

    // Missing -config operand must return usage error (1).
    let code_missing_arg = conform_run_cli(
        &["-trace", "/trace.jsonl", "/M.tla", "-config"]
            .into_iter()
            .map(String::from)
            .collect::<Vec<_>>(),
        host,
        &[],
    );
    assert_eq!(code_missing_arg, 1);
}

// -----------------------------------------------------------------------------
// F-30: `conform` invariant pruning & hidden intermediate state checking
// -----------------------------------------------------------------------------

#[test]
fn f30_conform_two_line_repro_exits_12_and_checks_hidden_states() {
    let host = CaptureHost::new();
    // Exact F-30 two-line reproduction:
    // Line 1 permits x=0 (safe) and x=1 (violates Inv).
    // Line 2 observes x=2, proving the only matching history started at x=1 (violating Inv).
    let tla = r#"
---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..1
Next == x' = x + 1
Inv == x # 1
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let model = build_in_memory(tla, cfg, host.clone());

    let rep = check_trace(&model, "{\"state\":{}}\n{\"state\":{\"x\":2}}\n", &ConformOptions::default());
    assert_eq!(rep.status, "invariant", "F-30 must report invariant violation, got {} ({})", rep.status, rep.message);
    assert_eq!(rep.exit_code(), 12);
    assert_eq!(rep.name.as_deref(), Some("Inv"));
    assert_eq!(rep.line, Some(1));
    assert!(rep.behavior.as_ref().is_some_and(|b| b.len() == 2));

    // Genuine mismatch still reports mismatch (exit 20), not invariant violation.
    let rep_mis = check_trace(&model, "{\"state\":{}}\n{\"state\":{\"x\":99}}\n", &ConformOptions::default());
    assert_eq!(rep_mis.status, "mismatch");
    assert_eq!(rep_mis.exit_code(), EXIT_MISMATCH);

    // When a safe history survives alongside a violated one, trace conforms and -behavior prints the safe path.
    let tla_safe = r#"
---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..1
Next == IF x = 0 THEN x' = 2 ELSE x' = 3
Inv == x # 1
====
"#;
    let model_safe = build_in_memory(tla_safe, cfg, host.clone());
    let opts_beh = ConformOptions { behavior: true, ..Default::default() };
    let rep_ok = check_trace(&model_safe, "{\"state\":{}}\n{\"state\":{\"x\":2}}\n", &opts_beh);
    assert_eq!(rep_ok.status, "conforms");
    assert_eq!(rep_ok.exit_code(), 0);
    let beh = rep_ok.behavior.expect("behavior requested");
    assert_eq!(format!("{}", fasttlc::value::fmt(&beh[0].state.get(0))), "0");

    // Hidden intermediate state violating NeverFour must also exit 12.
    let tla_hidden = r#"
---- MODULE M ----
EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n < 5 /\ n' = n + 1
NeverFour == n /= 4
====
"#;
    let model_hidden = build_in_memory(tla_hidden, "INIT Init\nNEXT Next\nINVARIANT NeverFour\n", host);
    let opts_h5 = ConformOptions { hidden: 5, ..Default::default() };
    let rep_hidden = check_trace(&model_hidden, "{\"state\":{\"n\":0}}\n{\"state\":{\"n\":5}}\n", &opts_h5);
    assert_eq!(rep_hidden.status, "invariant", "hidden state n=4 violates NeverFour");
    assert_eq!(rep_hidden.exit_code(), 12);
    assert_eq!(rep_hidden.name.as_deref(), Some("NeverFour"));
}

// -----------------------------------------------------------------------------
// F-26 (+ Opus lone-surrogate catch), F-25, F-27, F-28, F-29: Strict JSON parity
// -----------------------------------------------------------------------------

#[test]
fn f26_f29_shared_json_string_surrogates_and_controls() {
    // Valid emoji surrogate pair round-trips in conform JSON parser.
    assert_eq!(parse_json("\"\\uD83D\\uDE00\"").unwrap(), Json::Str("😀".to_string()));
    assert_eq!(parse_json("\"\\uD83D\\uDE00\\uD83D\\uDE01\"").unwrap(), Json::Str("😀😁".to_string()));

    // Opus catch: lone high surrogate followed by plain char must be rejected (not swallow 'A').
    assert!(parse_json("\"\\uD800A\"").is_err(), "\\uD800A must be rejected");
    // Lone high surrogate followed by non-low \u escape must be rejected.
    assert!(parse_json("\"\\uD800\\u0041\"").is_err(), "\\uD800\\u0041 must be rejected");
    // Lone high surrogate at end of string must be rejected.
    assert!(parse_json("\"\\uD800\"").is_err(), "trailing \\uD800 must be rejected");
    // Lone low surrogate must be rejected.
    assert!(parse_json("\"\\uDC00\"").is_err(), "lone low surrogate \\uDC00 must be rejected");

    // F-29: unescaped control characters 0x00..=0x1F must be rejected.
    for ctrl in [0x00u8, 0x01, 0x08, 0x09, 0x0A, 0x0D, 0x1F] {
        let s = format!("\"a{}b\"", ctrl as char);
        assert!(parse_json(&s).is_err(), "unescaped control byte 0x{:02x} must be rejected", ctrl);
    }
    // Escaped control characters are valid RFC 8259.
    assert_eq!(parse_json("\"a\\tb\\nc\\u001f\"").unwrap(), Json::Str("a\tb\nc\x1f".to_string()));

    // Verify exact same surrogate & control handling in stdlib Json!ndJsonDeserialize.
    let host = CaptureHost::new();
    host.add_file("/emoji.jsonl", "{\"s\":\"\\uD83D\\uDE00\"}\n");
    let tla_ok = r#"
---- MODULE M ----
EXTENDS Json
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ ndJsonDeserialize("/emoji.jsonl")[1].s = "😀"
====
"#;
    let res = check_in_memory(tla_ok, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
    assert_eq!(res.status, "ok", "emoji surrogate pair must decode to 😀 in ndJsonDeserialize: {:?}", res.message);

    // Lone high surrogate \uD800A and raw tab must fail in ndJsonDeserialize too.
    for (fname, payload) in [
        ("/lone_hi_a.jsonl", "{\"s\":\"\\uD800A\"}\n"),
        ("/lone_hi_u.jsonl", "{\"s\":\"\\uD800\\u0041\"}\n"),
        ("/lone_lo.jsonl", "{\"s\":\"\\uDC00\"}\n"),
        ("/raw_tab.jsonl", "{\"s\":\"a\tb\"}\n"),
    ] {
        host.add_file(fname, payload);
        let tla_bad = format!(
            "---- MODULE M ----\nEXTENDS Json\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == ndJsonDeserialize(\"{}\")[1].s # \"\"\n====\n",
            fname
        );
        let res_bad = check_in_memory(&tla_bad, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
        assert_eq!(res_bad.status, "error", "malformed JSON {} must raise eval error", fname);
    }
}

#[test]
fn f25_stdlib_json_exact_decimal_and_bigint_conversion() {
    let host = CaptureHost::new();
    host.add_file(
        "/nums.jsonl",
        concat!(
            "{\"n\":340282366920938463463374607431768211457}\n",
            "{\"n\":-340282366920938463463374607431768211457}\n",
            "{\"n\":1.999999999999999999}\n",
            "{\"n\":-1.999999999999999999}\n",
            "{\"n\":1e40}\n",
            "{\"n\":1.5e2}\n",
            "{\"n\":1e-5}\n",
            "{\"n\":2147483648}\n",
        ),
    );
    let tla = r#"
---- MODULE M ----
EXTENDS Json, Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
D == ndJsonDeserialize("/nums.jsonl")
Inv == /\ x = 0
       /\ D[1].n = 1
       /\ D[2].n = -1
       /\ D[3].n = 1
       /\ D[4].n = -1
       /\ D[5].n = 0
       /\ D[6].n = 150
       /\ D[7].n = 0
       /\ D[8].n = -2147483647 - 1
====
"#;
    let res = check_in_memory(tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host);
    assert_eq!(res.status, "ok", "exact Gson BigDecimal.intValue() parity failed: {:?}", res.message);
}

#[test]
fn f27_f28_f29_conform_duplicate_keys_exact_integrality_and_number_grammar() {
    let host = CaptureHost::new();
    let tla = r#"
---- MODULE M ----
EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n < 5 /\ n' = n + 1
====
"#;
    let model = build_in_memory(tla, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n", host);

    // F-27: duplicate top-level or nested keys rejected with EXIT_TRACE_ERROR (21).
    let rep_dup = check_trace(&model, "{\"state\":{\"n\":0},\"state\":{\"n\":4}}\n", &ConformOptions::default());
    assert_eq!(rep_dup.status, "trace-error");
    assert_eq!(rep_dup.exit_code(), EXIT_TRACE_ERROR);

    assert!(parse_json("{\"a\":1,\"a\":2}").is_err());

    // F-28: non-exact decimals must NOT round to integers in conform.
    let rep_frac = check_trace(
        &model,
        "[{\"state\":{\"n\":0}},{\"state\":{\"n\":1.00000000000000001}}]",
        &ConformOptions::default(),
    );
    assert_eq!(rep_frac.status, "mismatch", "1.00000000000000001 must not match integer 1");
    assert_eq!(rep_frac.exit_code(), EXIT_MISMATCH);

    let rep_tiny = check_trace(&model, "{\"state\":{\"n\":1e-400}}\n", &ConformOptions::default());
    assert_eq!(rep_tiny.status, "mismatch", "1e-400 is non-zero and must not match integer 0");
    assert_eq!(rep_tiny.exit_code(), EXIT_MISMATCH);

    // Exact integral forms still match cleanly.
    let rep_exact = check_trace(
        &model,
        "[{\"state\":{\"n\":0e-400}},{\"state\":{\"n\":1.0}},{\"state\":{\"n\":0.02e2}}]",
        &ConformOptions::default(),
    );
    assert_eq!(rep_exact.status, "conforms", "exact integral notations must conform: {}", rep_exact.message);

    // F-29: malformed JSON numbers rejected with EXIT_TRACE_ERROR (21).
    for bad in [
        "{\"state\":{\"n\":00}}\n",
        "{\"state\":{\"n\":-01}}\n",
        "{\"state\":{\"n\":0.}}\n",
        "{\"state\":{\"n\":-}}\n",
        "{\"state\":{\"n\":1e}}\n",
        "{\"state\":{\"n\":1e+}}\n",
        "{\"state\":{\"n\":0},\"note\":\"raw\ttab\"}\n",
    ] {
        let rep = check_trace(&model, bad, &ConformOptions::default());
        assert_eq!(rep.status, "trace-error", "malformed trace {:?} must fail with trace-error, got {}", bad, rep.status);
        assert_eq!(rep.exit_code(), EXIT_TRACE_ERROR);
    }
}

// -----------------------------------------------------------------------------
// F-31: `conform -limit` must not double-count states matching both match & hidden
// -----------------------------------------------------------------------------

#[test]
fn f31_conform_limit_does_not_double_count_successor() {
    let host = CaptureHost::new();
    let tla = r#"
---- MODULE M ----
EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n < 5 /\ n' = n + 1
====
"#;
    let model = build_in_memory(tla, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n", host);
    let opts = ConformOptions { hidden: 1, limit: 1, ..Default::default() };
    let rep = check_trace(&model, "{\"state\":{\"n\":0}}\n{\"state\":{\"n\":1}}\n", &opts);
    assert_eq!(rep.status, "conforms", "single matching successor must not trip -limit 1: {}", rep.message);
    assert_eq!(rep.exit_code(), 0);
}

// -----------------------------------------------------------------------------
// F-22: Configurable `-D` JVM property store for `TLCGet("-D...")`
// -----------------------------------------------------------------------------

#[test]
fn f22_jvm_property_store_matches_java_tlc() {
    let _g = GLOBAL_LOCK.lock().unwrap();
    clear_jvm_props();

    let host = CaptureHost::new();
    // F-22 repro: without -Dfoo supplied, Java TLC returns "-Dfoo", so TLCGet("-Dfoo") = "false" is FALSE!
    let tla_unset_false = r#"
---- MODULE M ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ TLCGet("-Dfoo") = "false"
====
"#;
    let res_unset_false = check_in_memory(tla_unset_false, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
    assert_eq!(res_unset_false.status, "invariant-init", "unset -Dfoo must not return \"false\"");

    let tla_unset_key = r#"
---- MODULE M ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ TLCGet("-Dfoo") = "-Dfoo"
====
"#;
    let res_unset_key = check_in_memory(tla_unset_key, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
    assert_eq!(res_unset_key.status, "ok", "unset -Dfoo must return \"-Dfoo\" matching Java TLC");

    // Configured via set_jvm_props & parse_jvm_prop_arg
    let mut props = BTreeMap::new();
    props.insert("foo".to_string(), "true".to_string());
    set_jvm_props(props);
    assert!(parse_jvm_prop_arg("-Dbare"));
    assert!(parse_jvm_prop_arg("-Dmode=fast"));

    let tla_set = r#"
---- MODULE M ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == /\ x = 0
       /\ TLCGet("-Dfoo") = "true"
       /\ TLCGet("-Dbare") = ""
       /\ TLCGet("-Dmode") = "fast"
       /\ TLCSet("-Ddyn", "hello")
       /\ TLCGet("-Ddyn") = "\"hello\""
====
"#;
    let res_set = check_in_memory(tla_set, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host);
    assert_eq!(res_set.status, "ok", "configured -D props failed: {:?}", res_set.message);

    clear_jvm_props();
}

// -----------------------------------------------------------------------------
// F-23: POSTCONDITION runs on failure verdicts with CounterExample populated
// -----------------------------------------------------------------------------

#[test]
fn f23_postcondition_runs_on_failures_with_counterexample_and_preserves_verdict() {
    let _g = GLOBAL_LOCK.lock().unwrap();
    let _jm = JsonModeGuard::enter(false);

    // 1. Initial-state invariant violation
    let host1 = CaptureHost::new();
    let tla1 = r#"
---- MODULE M ----
EXTENDS TLC, TLCExt
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x # 0
Post == PrintT(<<"INIT_CE", CounterExample.state, ToTrace(CounterExample)>>)
====
"#;
    let res1 = check_in_memory(tla1, "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n", host1.clone());
    assert_eq!(res1.status, "invariant-init");
    assert!(
        host1.stdout().contains("INIT_CE") && host1.stdout().contains("[x |-> 0]"),
        "postcondition must run on initial invariant violation with CounterExample; stdout={}",
        host1.stdout()
    );

    // 2. Multi-step invariant violation with Post returning FALSE -> primary status ("invariant") preserved!
    let host2 = CaptureHost::new();
    let tla2 = r#"
---- MODULE M ----
EXTENDS TLC, TLCExt, Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x # 2
Post == PrintT(<<"STEP_CE", ToTrace(CounterExample)>>) /\ FALSE
====
"#;
    let res2 = check_in_memory(tla2, "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n", host2.clone());
    assert_eq!(res2.status, "invariant", "primary invariant verdict must be preserved even when Post is FALSE");
    assert!(
        host2.stdout().contains("STEP_CE") && host2.stdout().contains("<<[x |-> 0], [x |-> 1], [x |-> 2]>>"),
        "CounterExample must carry full 3-state trace; stdout={}",
        host2.stdout()
    );

    // 3. Liveness lasso violation populates action loop edge in CounterExample and preserves "liveness".
    let host3 = CaptureHost::new();
    let tla3 = r#"
---- MODULE M ----
EXTENDS TLC, TLCExt, Naturals
VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 1
B == x = 1 /\ x' = 0
Next == A \/ B
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == <>(x = 2)
Post == PrintT(<<"LASSO_CE", CounterExample.state, CounterExample.action>>)
====
"#;
    let res3 = check_in_memory(tla3, "SPECIFICATION Spec\nPROPERTY Prop\nPOSTCONDITION Post\n", host3.clone());
    assert_eq!(res3.status, "liveness");
    let out3 = host3.stdout();
    assert!(out3.contains("LASSO_CE") && out3.contains("\"A\"") && out3.contains("\"B\""), "liveness CE must include lasso edges; stdout={}", out3);

    // 4. Successful run still fails if POSTCONDITION is FALSE (and CounterExample is empty).
    let host4 = CaptureHost::new();
    let tla4 = r#"
---- MODULE M ----
EXTENDS TLC, TLCExt
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Post == PrintT(<<"OK_CE", CounterExample.state>>) /\ (CounterExample.state # {})
====
"#;
    let res4 = check_in_memory(tla4, "INIT Init\nNEXT Next\nPOSTCONDITION Post\n", host4.clone());
    assert_eq!(res4.status, "error");
    assert_eq!(res4.code, Some(2404));
    assert!(host4.stdout().contains("<<\"OK_CE\", {}>>"));
}

// -----------------------------------------------------------------------------
// F-24: `TLCExt!Trace` reconstructs current predecessor trace across depths
// -----------------------------------------------------------------------------

#[test]
fn f24_tlcext_trace_reconstructs_full_predecessor_trace() {
    let host = CaptureHost::new();
    // Exact F-24 repro (initial state, Len(Trace) = 1).
    let tla_init = r#"
---- MODULE M ----
EXTENDS TLCExt, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ Len(Trace) = 1 /\ Trace[1].x = 0
====
"#;
    let res_init = check_in_memory(tla_init, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
    assert_eq!(res_init.status, "ok", "Trace failed on initial state: {:?}", res_init.message);

    // Multi-step BFS trace reconstruction across depths 1, 2, 3 in both Next and Inv.
    let tla_multi = r#"
---- MODULE M ----
EXTENDS TLCExt, Naturals, Sequences
VARIABLE x
Init == x = 0
Next == /\ x < 3
        /\ Len(Trace) = x + 1
        /\ Trace[Len(Trace)].x = x
        /\ x' = x + 1
Inv == /\ Len(Trace) = x + 1
       /\ Trace[1].x = 0
       /\ Trace[Len(Trace)].x = x
       /\ \A i \in 1..Len(Trace) : Trace[i].x = i - 1
====
"#;
    let res_multi = check_in_memory(tla_multi, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n", host.clone());
    assert_eq!(res_multi.status, "ok", "multi-depth Trace failed: {:?}", res_multi.message);
    assert_eq!(res_multi.distinct, 4);

    // Trace violation at depth 3 catches the bug cleanly.
    let tla_fail = r#"
---- MODULE M ----
EXTENDS TLCExt, Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Len(Trace) < 3
====
"#;
    let res_fail = check_in_memory(tla_fail, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n", host);
    assert_eq!(res_fail.status, "invariant");
    assert_eq!(res_fail.trace.as_ref().map(|t| t.len()), Some(3));
}

// -----------------------------------------------------------------------------
// F-33..F-39: Stdlib evaluator parity
// -----------------------------------------------------------------------------

#[test]
fn f33_zero_pow_zero_is_undefined() {
    let host = CaptureHost::new();
    let tla_bad = r#"
---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ 0^0 = 1
====
"#;
    let res_bad = check_in_memory(tla_bad, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
    assert_eq!(res_bad.status, "error", "0^0 must raise an error");
    assert!(res_bad.message.as_deref().unwrap_or("").contains("0^0 is undefined"));

    let tla_ok = r#"
---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == 5^0 = 1 /\ 0^5 = 0 /\ (-1)^3 = -1 /\ (-2)^31 = -2147483647 - 1
====
"#;
    let res_ok = check_in_memory(tla_ok, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host);
    assert_eq!(res_ok.status, "ok", "valid exponentiation failed: {:?}", res_ok.message);
}

#[test]
fn f34_div_and_real_div_check_32bit_overflow() {
    let host = CaptureHost::new();
    let tla_div = r#"
---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ ((-2147483647 - 1) \div (-1)) > 0
====
"#;
    let res_div = check_in_memory(tla_div, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
    assert_eq!(res_div.status, "error", "i32::MIN \\div -1 must overflow");
    assert!(res_div.message.as_deref().unwrap_or("").contains("Overflow"));

    let tla_rdiv = r#"
---- MODULE M ----
EXTENDS Reals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ ((-2147483647 - 1) / (-1)) > 0
====
"#;
    let res_rdiv = check_in_memory(tla_rdiv, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
    assert_eq!(res_rdiv.status, "error", "i32::MIN / -1 must overflow");
    assert!(res_rdiv.message.as_deref().unwrap_or("").contains("Overflow"));

    let tla_ok = r#"
---- MODULE M ----
EXTENDS Reals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ((-7) \div 2 = -4) /\ ((-7) % 2 = 1) /\ (6 / 2 = 3)
====
"#;
    let res_ok = check_in_memory(tla_ok, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host);
    assert_eq!(res_ok.status, "ok");
}

#[test]
fn f35_f36_bag_validation_and_bag_of_all_overflow() {
    let host = CaptureHost::new();
    // F-35: invalid bag multiplicities must raise errors instead of becoming 0.
    for expr in [
        "BagCardinality(<<TRUE>>) = 0",
        "BagCardinality(<<0>>) = 0",
        "BagCardinality(<<-1>>) = 0",
        "BagIn(1, <<TRUE>>)",
        "CopiesIn(1, <<TRUE>>) = 0",
        "(<<0>> (+) EmptyBag) = EmptyBag",
        "(<<TRUE>> (-) EmptyBag) = EmptyBag",
        "(<<TRUE>> \\sqsubseteq <<1>>)",
        "SubBag(<<0>>) = {}",
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Bags, Integers\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {}\n====\n",
            expr
        );
        let res = check_in_memory(&tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
        assert_eq!(res.status, "error", "invalid bag expression `{}` must error", expr);
    }

    // Valid bag operations still work.
    let tla_ok = r#"
---- MODULE M ----
EXTENDS Bags, Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
B1 == SetToBag({1, 2})
B2 == B1 (+) SetToBag({1})
Inv == /\ IsABag(B2)
       /\ BagCardinality(B2) = 3
       /\ CopiesIn(1, B2) = 2
       /\ BagIn(1, B2)
       /\ ~BagIn(1, <<0>>)
       /\ CopiesIn(1, <<0>>) = 0
       /\ (B2 (-) B1) = SetToBag({1})
====
"#;
    let res_ok = check_in_memory(tla_ok, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
    assert_eq!(res_ok.status, "ok", "valid bag ops failed: {:?}", res_ok.message);

    // F-36: BagOfAll must check 32-bit multiplicity overflow.
    let tla_ovf = r#"
---- MODULE M ----
EXTENDS Bags, Naturals
VARIABLE x
K(i) == IF i > 0 THEN 1 ELSE 2
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ BagOfAll(K, <<2147483647, 1>>)[1] > 0
====
"#;
    let res_ovf = check_in_memory(tla_ovf, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host);
    assert_eq!(res_ovf.status, "error", "BagOfAll overflow must error");
    assert!(res_ovf.message.as_deref().unwrap_or("").contains("Overflow"));
}

#[test]
fn f37_sort_seq_requires_boolean_and_never_panics_on_inconsistent_comparator() {
    let host = CaptureHost::new();
    // Non-boolean comparator must raise an error.
    let tla_nonbool = r#"
---- MODULE M ----
EXTENDS TLC
VARIABLE x
Cmp(a, b) == a
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ SortSeq(<<2, 1>>, Cmp) = <<2, 1>>
====
"#;
    let res_nonbool = check_in_memory(tla_nonbool, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
    assert_eq!(res_nonbool.status, "error", "non-boolean SortSeq comparator must error");

    // Inconsistent comparators (always TRUE, cyclic rock-paper-scissors) must NOT panic!
    let tla_inconsistent = r#"
---- MODULE M ----
EXTENDS TLC, Naturals, Sequences
VARIABLE x
AlwaysTrue(a, b) == TRUE
Cyclic(a, b) == (a = 1 /\ b = 2) \/ (a = 2 /\ b = 3) \/ (a = 3 /\ b = 1)
Init == x = 0
Next == UNCHANGED x
Inv == /\ Len(SortSeq(<<1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20>>, AlwaysTrue)) = 20
       /\ Len(SortSeq(<<1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3>>, Cyclic)) = 12
       /\ SortSeq(<<3, 1, 2, 1>>, <) = <<1, 1, 2, 3>>
       /\ SortSeq(<<3, 1, 2, 1>>, <=) = <<1, 1, 2, 3>>
       /\ SortSeq(<<1, 3, 2>>, >) = <<3, 2, 1>>
====
"#;
    let res_inc = check_in_memory(tla_inconsistent, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host);
    assert_eq!(res_inc.status, "ok", "SortSeq must not panic on inconsistent comparators: {:?}", res_inc.message);
}

#[test]
fn f38_tlcset_validates_keys() {
    let host = CaptureHost::new();
    // Unknown string key must fail.
    let tla_bad_str = r#"
---- MODULE M ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ TLCSet("oops", 1)
====
"#;
    let res_bad_str = check_in_memory(tla_bad_str, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
    assert_eq!(res_bad_str.status, "error", "unknown TLCSet string key must error");

    // Negative integer register must fail.
    let tla_bad_neg = r#"
---- MODULE M ----
EXTENDS TLC, Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ TLCSet(-1, 1)
====
"#;
    let res_bad_neg = check_in_memory(tla_bad_neg, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
    assert_eq!(res_bad_neg.status, "error", "negative TLCSet integer register must error");

    // Valid TLCSet keys (nonnegative int, s:named, exit, pause, -Dprop) succeed.
    let tla_ok = r#"
---- MODULE M ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == /\ TLCSet(0, 42) /\ TLCGet(0) = 42
       /\ TLCSet("s:flag", TRUE) /\ TLCGet("s:flag") = TRUE
       /\ TLCSet("exit", FALSE)
       /\ TLCSet("pause", FALSE)
       /\ TLCSet("-Dcustom", 7) /\ TLCGet("-Dcustom") = "7"
====
"#;
    let res_ok = check_in_memory(tla_ok, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host);
    assert_eq!(res_ok.status, "ok", "valid TLCSet keys failed: {:?}", res_ok.message);
}

#[test]
fn f39_string_subseq_utf16_indexing_and_strict_bounds() {
    let host = CaptureHost::new();
    // Out-of-range bounds on strings must error (never silently clamp).
    for expr in [
        "SubSeq(\"abc\", 0, 1) = \"a\"",
        "SubSeq(\"abc\", 1, 4) = \"abc\"",
        "SubSeq(\"abc\", 5, 6) = \"\"",
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {}\n====\n",
            expr
        );
        let res = check_in_memory(&tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host.clone());
        assert_eq!(res.status, "error", "out-of-bounds string SubSeq `{}` must error", expr);
    }

    // Valid UTF-16 indexing and empty-range (m > n) parity.
    let tla_ok = r#"
---- MODULE M ----
EXTENDS Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == /\ Len("😀x") = 3
       /\ SubSeq("😀x", 1, 2) = "😀"
       /\ SubSeq("😀x", 3, 3) = "x"
       /\ SubSeq("abc", 5, 4) = ""
       /\ SubSeq("abc", 2, 3) = "bc"
====
"#;
    let res_ok = check_in_memory(tla_ok, "INIT Init\nNEXT Next\nINVARIANT Inv\n", host);
    assert_eq!(res_ok.status, "ok", "UTF-16 string SubSeq failed: {:?}", res_ok.message);
}

// -----------------------------------------------------------------------------
// F-58: `-json` mode isolates Print/PrintT to stderr so stdout is valid JSON
// -----------------------------------------------------------------------------

#[test]
fn f58_json_mode_routes_print_to_stderr_and_keeps_stdout_valid_json() {
    let _g = GLOBAL_LOCK.lock().unwrap();

    // 1. Model checking with JsonModeGuard(true): PrintT goes to stderr, stdout has pure JSON.
    let host = CaptureHost::new();
    let tla = r#"
---- MODULE M ----
EXTENDS TLC
VARIABLE x
Init == x = 0 /\ PrintT(<<"init_msg", x>>)
Next == UNCHANGED x /\ PrintT(<<"step_msg", x>>)
====
"#;
    let model = build_in_memory(tla, "INIT Init\nNEXT Next\n", host.clone());
    {
        let _jm = JsonModeGuard::enter(true);
        let (res, _) = model_check(
            &model,
            CheckOptions { check_deadlock: true, record_graph: false, lncheck: LnCheck::Final, par: None, store: None },
            &mut NoEvents,
        );
        assert_eq!(res.status, "ok");
        host.print(&format!("{}\n", result_json(&model, &res, false)));
    }
    let out = host.stdout();
    let err = host.stderr();
    assert!(
        parse_json(&out).is_ok(),
        "stdout in JSON mode must parse as a single valid JSON object; got:\n{}",
        out
    );
    assert!(err.contains("init_msg") && err.contains("step_msg"), "PrintT must route to stderr; got:\n{}", err);

    // 2. `conform -json` automatically activates JsonModeGuard(true) so PrintT in spec does not corrupt JSON.
    let chost = CaptureHost::new();
    chost.add_file("/M.tla", tla);
    chost.add_file("/M.cfg", "INIT Init\nNEXT Next\n");
    chost.add_file("/trace.jsonl", "{\"state\":{\"x\":0}}\n");
    let code = conform_run_cli(
        &["-json", "-trace", "/trace.jsonl", "/M.tla"]
            .into_iter()
            .map(String::from)
            .collect::<Vec<_>>(),
        chost.clone(),
        &[],
    );
    assert_eq!(code, 0);
    assert!(
        parse_json(&chost.stdout()).is_ok(),
        "conform -json stdout must be pure valid JSON; got:\n{}",
        chost.stdout()
    );
    assert!(chost.stderr().contains("init_msg"), "conform -json PrintT must go to stderr; got:\n{}", chost.stderr());
}
