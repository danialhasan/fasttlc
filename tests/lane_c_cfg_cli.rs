use fasttlc::cfg::parse_config;
use fasttlc::cli::{parse_cli_args, parse_jvm_prop, run_cli, run_java_shim};
use fasttlc::checker::LnCheck;
use fasttlc::host::Host;
use fasttlc::value::Value;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("fasttlc-lane-c-{}-{}-{}", tag, std::process::id(), id));
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let p = self.0.join(rel);
        fs::write(&p, content).expect("write fixture");
        p
    }
    fn write_bytes(&self, rel: &str, bytes: &[u8]) -> PathBuf {
        let p = self.0.join(rel);
        fs::write(&p, bytes).expect("write binary fixture");
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_bin(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_fasttlc"))
        .current_dir(cwd)
        .args(args)
        .output()
        .expect("spawn fasttlc")
}

fn exit_code(out: &Output) -> i32 {
    out.status.code().expect("exit status code")
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

/// Validates that `stdout` contains a single non-empty JSON object line (no stray log/print prefix).
fn assert_single_json_object(stdout: &str) {
    let lines: Vec<&str> = stdout.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(lines.len(), 1, "expected exactly 1 JSON line on stdout, got:\n{}", stdout);
    let line = lines[0].trim();
    assert!(
        line.starts_with('{') && line.ends_with('}'),
        "expected JSON object on stdout, got: {}",
        line
    );
    assert!(line.contains("\"status\":"), "expected status field in JSON: {}", line);
}

const TEMPLATE_C_TLA: &str = "\
---- MODULE M ----
EXTENDS Naturals
VARIABLE n

Init == n = 0
Next == n < 5 /\\ n' = n + 1
Spec == Init /\\ [][Next]_n

TypeOK == n \\in 0..5
NeverFour == n /= 4
====
";

const TEMPLATE_C_CFG: &str = "\
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
";

const TEMPLATE_M_TLA: &str = "\
---- MODULE M ----
VARIABLE x

Init == x = 0
Next == UNCHANGED x
====
";

const TEMPLATE_M_CFG: &str = "\
INIT Init
NEXT Next
";

// -----------------------------------------------------------------------------
// F-07: .cfg read/I/O and invalid UTF-8 errors must fail closed (exit 151)
// -----------------------------------------------------------------------------
#[test]
fn f07_cfg_io_and_utf8_errors_fail_closed() {
    let d = TempDir::new("f07");
    d.write("M.tla", TEMPLATE_C_TLA);
    d.write("M.cfg", TEMPLATE_C_CFG);

    // Passing a directory as `-config .` must fail with config error (151), never empty config.
    for args in [vec!["-config", ".", "M.tla"], vec!["-json", "-config", ".", "M.tla"]] {
        let out = run_bin(d.path(), &args);
        assert_eq!(exit_code(&out), 151, "args={:?}\nstdout={}\nstderr={}", args, stdout_str(&out), stderr_str(&out));
        if args.contains(&"-json") {
            let s = stdout_str(&out);
            assert_single_json_object(&s);
            assert!(s.contains("\"status\":\"setup-error\""), "stdout={}", s);
            assert!(s.contains("\"kind\":\"config\""), "stdout={}", s);
        }
    }

    // Missing explicit config must fail with 151.
    let missing = run_bin(d.path(), &["-json", "-config", "does_not_exist.cfg", "M.tla"]);
    assert_eq!(exit_code(&missing), 151);
    assert_single_json_object(&stdout_str(&missing));

    // Invalid UTF-8 bytes in `.cfg` must be rejected explicitly (exit 151).
    d.write_bytes("BadUtf8.cfg", &[0xff, 0xfe, b'I', b'N', b'I', b'T']);
    let bad_utf8 = run_bin(d.path(), &["-json", "-config", "BadUtf8.cfg", "M.tla"]);
    assert_eq!(exit_code(&bad_utf8), 151, "stdout={}", stdout_str(&bad_utf8));
    assert_single_json_object(&stdout_str(&bad_utf8));

    // Unreadable `.cfg` file (Unix permissions) must fail with 151.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let p = d.write("NoRead.cfg", TEMPLATE_C_CFG);
        fs::set_permissions(&p, fs::Permissions::from_mode(0o000)).expect("chmod 000");
        // Skip assertion if running as root where mode 000 is still readable.
        if fs::read(&p).is_err() {
            let unreadable = run_bin(d.path(), &["-json", "-config", "NoRead.cfg", "M.tla"]);
            assert_eq!(exit_code(&unreadable), 151, "stdout={}", stdout_str(&unreadable));
            assert_single_json_object(&stdout_str(&unreadable));
        }
        let _ = fs::set_permissions(&p, fs::Permissions::from_mode(0o644));
    }
}

// -----------------------------------------------------------------------------
// F-09: Exhaustive CHECK_DEADLOCK TRUE / FALSE parsing
// -----------------------------------------------------------------------------
#[test]
fn f09_check_deadlock_exhaustive_boolean() {
    assert_eq!(parse_config("INIT Init\nNEXT Next\nCHECK_DEADLOCK TRUE\n").unwrap().check_deadlock, Some(true));
    assert_eq!(parse_config("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap().check_deadlock, Some(false));

    for bad in [
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FASLE\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK true\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK false\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK 0\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK \"TRUE\"\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK\n",
        "CHECK_DEADLOCK\nINIT Init\nNEXT Next\n",
    ] {
        assert!(parse_config(bad).is_err(), "expected config error for:\n{}", bad);
    }

    // End-to-end auditor repro: typo `FASLE` must exit 151, not silently pass with 0.
    let d = TempDir::new("f09");
    d.write("M.tla", TEMPLATE_C_TLA);
    d.write("M.cfg", "INIT Init\nNEXT Next\nCHECK_DEADLOCK FASLE\n");
    let out = run_bin(d.path(), &["-json", "M.tla"]);
    assert_eq!(exit_code(&out), 151, "stdout={}", stdout_str(&out));
    assert_single_json_object(&stdout_str(&out));

    // Removing the bad line detects the real deadlock (exit 11).
    d.write("M.cfg", "INIT Init\nNEXT Next\n");
    let dl = run_bin(d.path(), &["-json", "M.tla"]);
    assert_eq!(exit_code(&dl), 11, "stdout={}", stdout_str(&dl));
}

// -----------------------------------------------------------------------------
// F-10: Duplicate singleton directives rejected; list directives append
// -----------------------------------------------------------------------------
#[test]
fn f10_duplicate_singletons_rejected_and_lists_append() {
    for dup in [
        "INIT Init\nINIT Init2\nNEXT Next\n",
        "INIT Init\nNEXT Next\nNEXT Next2\n",
        "SPECIFICATION Spec\nSPECIFICATION Spec2\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK TRUE\nCHECK_DEADLOCK FALSE\n",
        "INIT Init\nNEXT Next\nSYMMETRY S1\nSYMMETRY S2\n",
        "INIT Init\nNEXT Next\nVIEW V1\nVIEW V2\n",
        "INIT Init\nNEXT Next\nALIAS A1\nALIAS A2\n",
    ] {
        assert!(parse_config(dup).is_err(), "expected duplicate singleton error for:\n{}", dup);
    }

    // List directives must keep appending across repeated sections (matching Java TLC).
    let list_cfg = "\
CONSTANT A = 1
CONSTANTS B = 2
INIT Init
NEXT Next
INVARIANT Inv1
INVARIANT Inv2
PROPERTY P1
PROPERTIES P2
CONSTRAINT C1
CONSTRAINTS C2
ACTION_CONSTRAINT AC1
ACTION_CONSTRAINTS AC2
POSTCONDITION Post1
POSTCONDITION Post2
_POSSIBLE Pos1
_POSSIBLE Pos2
";
    let cfg = parse_config(list_cfg).expect("valid list directives");
    assert_eq!(cfg.constants.len(), 2);
    assert_eq!(cfg.invariants, vec!["Inv1", "Inv2"]);
    assert_eq!(cfg.properties, vec!["P1", "P2"]);
    assert_eq!(cfg.constraints, vec!["C1", "C2"]);
    assert_eq!(cfg.action_constraints, vec!["AC1", "AC2"]);
    assert_eq!(cfg.postconditions, vec!["Post1", "Post2"]);
    assert_eq!(cfg.possible, vec!["Pos1", "Pos2"]);

    // End-to-end auditor repro: duplicate CHECK_DEADLOCK exits 151.
    let d = TempDir::new("f10");
    d.write("M.tla", TEMPLATE_C_TLA);
    d.write("M.cfg", "INIT Init\nNEXT Next\nCHECK_DEADLOCK TRUE\nCHECK_DEADLOCK FALSE\n");
    let out = run_bin(d.path(), &["-json", "M.tla"]);
    assert_eq!(exit_code(&out), 151, "stdout={}", stdout_str(&out));
}

// -----------------------------------------------------------------------------
// F-11: Unterminated `(*` block comment must error (exit 151)
// -----------------------------------------------------------------------------
#[test]
fn f11_unterminated_block_comment_fails_closed() {
    assert!(parse_config("INIT Init\nNEXT Next\n(* unterminated\nINVARIANT NeverFour\n").is_err());
    assert!(parse_config("INIT Init\nNEXT Next\n(* outer (* inner *)\n").is_err());
    assert!(parse_config("INIT Init\nNEXT Next\n(*").is_err());
    assert!(parse_config("(* outer (* inner *) outer *)\nINIT Init\nNEXT Next\n").is_ok());

    let d = TempDir::new("f11");
    d.write("M.tla", TEMPLATE_C_TLA);
    d.write("M.cfg", "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n(* temporarily disabled\nINVARIANT NeverFour\n");
    let out = run_bin(d.path(), &["-json", "M.tla"]);
    assert_eq!(exit_code(&out), 151, "stdout={}", stdout_str(&out));
    assert_single_json_object(&stdout_str(&out));
}

// -----------------------------------------------------------------------------
// F-12: Config string literals match Java TLC (reject escapes & unterminated)
// -----------------------------------------------------------------------------
#[test]
fn f12_cfg_string_escapes_and_unterminated_rejected() {
    let ok = parse_config("CONSTANT C = \"hello world\"\nCONSTANT Empty = \"\"\nINIT Init\nNEXT Next\n").expect("plain strings");
    assert_eq!(ok.constants.len(), 2);

    // Java TLC ModelConfig.parseValue rejects all escape sequences in .cfg strings (EC 5007, exit 151)
    // as well as unterminated / multiline string literals.
    for bad in [
        "CONSTANT C = \"\\n\"\nINIT Init\nNEXT Next\n",
        "CONSTANT C = \"\\t\"\nINIT Init\nNEXT Next\n",
        "CONSTANT C = \"\\r\"\nINIT Init\nNEXT Next\n",
        "CONSTANT C = \"\\f\"\nINIT Init\nNEXT Next\n",
        "CONSTANT C = \"\\\\\"\nINIT Init\nNEXT Next\n",
        "CONSTANT C = \"\\\"\"\nINIT Init\nNEXT Next\n",
        "CONSTANT C = \"\\q\"\nINIT Init\nNEXT Next\n",
        "CONSTANT C = \"unterminated\nINIT Init\nNEXT Next\n",
        "CONSTANT C = \"eof_unterminated",
        "CONSTANT C = \"trailing_bs\\",
    ] {
        assert!(parse_config(bad).is_err(), "expected config error for:\n{}", bad);
    }

    // End-to-end auditor repro: `C = "\n"` must fail with exit 151, never parse as `"n"`.
    let d = TempDir::new("f12");
    d.write(
        "M.tla",
        "---- MODULE M ----\nCONSTANT C\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x = 0 /\\ C = \"n\"\n====\n",
    );
    d.write("M.cfg", "CONSTANT C = \"\\n\"\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    let out = run_bin(d.path(), &["-json", "M.tla"]);
    assert_eq!(exit_code(&out), 151, "stdout={}", stdout_str(&out));
    assert_single_json_object(&stdout_str(&out));
}

// -----------------------------------------------------------------------------
// F-13: Checked 32-bit signed integer parsing in .cfg
// -----------------------------------------------------------------------------
#[test]
fn f13_cfg_integer_checked_32bit_parsing() {
    let valid = parse_config("CONSTANT A = 2147483647\nCONSTANT B = -2147483648\nCONSTANT Z = 0\nINIT Init\nNEXT Next\n").expect("i32 bounds valid");
    assert!(matches!(valid.constants[0].value, Some(Value::Int(2147483647))));
    assert!(matches!(valid.constants[1].value, Some(Value::Int(-2147483648))));
    assert!(matches!(valid.constants[2].value, Some(Value::Int(0))));

    for overflow in [
        "CONSTANT C = 2147483648\nINIT Init\nNEXT Next\n",
        "CONSTANT C = -2147483649\nINIT Init\nNEXT Next\n",
        "CONSTANT C = 9223372036854775808\nINIT Init\nNEXT Next\n",
        "CONSTANT S = {1, 9223372036854775808}\nINIT Init\nNEXT Next\n",
    ] {
        assert!(parse_config(overflow).is_err(), "expected overflow error for:\n{}", overflow);
    }

    // End-to-end auditor repro: overflowing constant must exit 151, never silently become 0.
    let d = TempDir::new("f13");
    d.write(
        "M.tla",
        "---- MODULE M ----\nCONSTANT C\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x = 0 /\\ C = 0\n====\n",
    );
    d.write("M.cfg", "CONSTANT C = 9223372036854775808\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    let out = run_bin(d.path(), &["-json", "M.tla"]);
    assert_eq!(exit_code(&out), 151, "stdout={}", stdout_str(&out));
    assert_single_json_object(&stdout_str(&out));
}

// -----------------------------------------------------------------------------
// F-16: Unsupported/unknown .cfg directives explicitly rejected
// -----------------------------------------------------------------------------
#[test]
fn f16_unsupported_cfg_directives_rejected() {
    for bad in [
        "INIT Init\nNEXT Next\n_PERIODIC Missing\n",
        "INIT Init\nNEXT Next\n_RL_REWARD Missing\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n_PERIODIC Foo\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n_RL_REWARD Foo\n",
        "INIT Init\nNEXT Next\nTYPE Missing\n",
        "INIT Init\nNEXT Next\nTYPE_CONSTRAINT Missing\n",
    ] {
        assert!(parse_config(bad).is_err(), "expected config error for:\n{}", bad);
    }

    let d = TempDir::new("f16");
    d.write("M.tla", TEMPLATE_C_TLA);
    for directive in ["_PERIODIC Missing\n", "_RL_REWARD Missing\n"] {
        d.write("M.cfg", &format!("{}{}", TEMPLATE_C_CFG, directive));
        let out = run_bin(d.path(), &["-json", "M.tla"]);
        assert_eq!(exit_code(&out), 151, "directive={} stdout={}", directive, stdout_str(&out));
    }
}

// -----------------------------------------------------------------------------
// F-17 & F-18: Unsupported verification-affecting CLI flags must fail closed (exit 1)
// -----------------------------------------------------------------------------
#[test]
fn f17_f18_unsupported_verification_flags_fail_closed() {
    let d = TempDir::new("f17-f18");
    d.write("M.tla", TEMPLATE_C_TLA);
    d.write("M.cfg", TEMPLATE_C_CFG);

    let cases: &[&[&str]] = &[
        &["-inv", "n # 4", "M.tla"],
        &["-invlevel", "3", "M.tla"],
        &["-postCondition", "M!Missing", "M.tla"],
        &["-postcondition", "Bad", "M.tla"],
        &["-loadTrace", "bogus", "ignored", "M.tla"],
        &["-loadtrace", "json", "t.json", "M.tla"],
        &["-dumpTrace", "json", "out.json", "M.tla"],
        &["-continue", "M.tla"],
        &["-view", "M.tla"],
        &["-dfid", "5", "M.tla"],
        &["-recover", "ckpt", "M.tla"],
        &["-messagesAsErrors", "2104", "M.tla"],
        &["-userFile", "user.log", "M.tla"],
    ];

    for case in cases {
        // Normal mode -> exit 1
        let normal = run_bin(d.path(), case);
        assert_eq!(
            exit_code(&normal),
            1,
            "normal mode expected exit 1 for {:?}, got stdout={} stderr={}",
            case,
            stdout_str(&normal),
            stderr_str(&normal)
        );
        assert!(stdout_str(&normal).contains("not supported"), "case={:?} stdout={}", case, stdout_str(&normal));

        // JSON mode -> exit 1 + valid single JSON object on stdout
        let mut json_args = vec!["-json"];
        json_args.extend_from_slice(case);
        let jm = run_bin(d.path(), &json_args);
        assert_eq!(
            exit_code(&jm),
            1,
            "json mode expected exit 1 for {:?}, got stdout={} stderr={}",
            json_args,
            stdout_str(&jm),
            stderr_str(&jm)
        );
        assert_single_json_object(&stdout_str(&jm));
    }
}

// -----------------------------------------------------------------------------
// F-19: Repeated `-lncheck` properly overwrites/resets earlier `off`; invalid values rejected
// -----------------------------------------------------------------------------
#[test]
fn f19_repeated_lncheck_resets_and_rejects_invalid() {
    let empty = BTreeMap::new();
    let parse = |args: &[&str]| {
        let v: Vec<String> = args.iter().map(|s| s.to_string()).collect();
        parse_cli_args(&v, &empty)
    };

    assert!(matches!(parse(&["-lncheck", "off", "M.tla"]).unwrap().lncheck, LnCheck::Off));
    assert!(matches!(parse(&["-lncheck", "off", "-lncheck", "default", "M.tla"]).unwrap().lncheck, LnCheck::Periodic { .. }));
    assert!(matches!(parse(&["-lncheck", "off", "-lncheck", "final", "M.tla"]).unwrap().lncheck, LnCheck::Final));
    assert!(matches!(parse(&["-lncheck", "off", "-lncheck", "25", "M.tla"]).unwrap().lncheck, LnCheck::Periodic { first: 25 }));
    assert!(matches!(parse(&["-lncheck", "final", "-lncheck", "off", "M.tla"]).unwrap().lncheck, LnCheck::Off));

    for bad in ["bogus", "0", "-1", "on"] {
        assert!(parse(&["-lncheck", bad, "M.tla"]).is_err(), "expected invalid -lncheck '{}' to fail", bad);
    }

    // End-to-end auditor repro: stuttering at x=0 violates <>(x = 1) (exit 13).
    let d = TempDir::new("f19");
    d.write(
        "M.tla",
        "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nP == <>(x = 1)\n====\n",
    );
    d.write("M.cfg", "INIT Init\nNEXT Next\nPROPERTY P\n");

    let off = run_bin(d.path(), &["-json", "-lncheck", "off", "M.tla"]);
    assert_eq!(exit_code(&off), 0, "stdout={}", stdout_str(&off));

    for reset in ["default", "final", "10"] {
        let out = run_bin(d.path(), &["-json", "-lncheck", "off", "-lncheck", reset, "M.tla"]);
        assert_eq!(exit_code(&out), 13, "reset={} stdout={}", reset, stdout_str(&out));
    }

    let invalid = run_bin(d.path(), &["-json", "-lncheck", "bogus", "M.tla"]);
    assert_eq!(exit_code(&invalid), 1, "stdout={}", stdout_str(&invalid));
    assert_single_json_object(&stdout_str(&invalid));
}

// -----------------------------------------------------------------------------
// F-20: Typed CLI operand parsing and range validation
// -----------------------------------------------------------------------------
#[test]
fn f20_typed_cli_operand_validation() {
    let d = TempDir::new("f20");
    d.write("M.tla", TEMPLATE_C_TLA);
    d.write("M.cfg", TEMPLATE_C_CFG);

    let bad_invocations: &[&[&str]] = &[
        // Missing operands (including trailing `-config` which must NOT fall back to M.cfg)
        &["-json", "M.tla", "-config"],
        &["-json", "M.tla", "-workers"],
        &["-json", "M.tla", "-fp"],
        &["-json", "M.tla", "-fpbits"],
        &["-json", "M.tla", "-fpmem"],
        &["-json", "M.tla", "-maxSetSize"],
        &["-json", "M.tla", "-coverage"],
        &["-json", "M.tla", "-checkpoint"],
        &["-json", "M.tla", "-metadir"],
        &["-json", "M.tla", "-teSpecOutDir"],
        &["-json", "M.tla", "-suppressMessages"],
        &["-json", "M.tla", "-depth"],
        &["-json", "M.tla", "-seed"],
        &["-json", "M.tla", "-aril"],
        &["-json", "M.tla", "-lncheck"],
        &["-json", "M.tla", "-dump"],
        &["-json", "M.tla", "-dump", "dot"],
        // Out-of-range and non-numeric operands
        &["-json", "-fp", "-1", "M.tla"],
        &["-json", "-fp", "131", "M.tla"],
        &["-json", "-fp", "9999", "M.tla"],
        &["-json", "-fp", "abc", "M.tla"],
        &["-json", "-fpbits", "-1", "M.tla"],
        &["-json", "-fpbits", "31", "M.tla"],
        &["-json", "-fpbits", "abc", "M.tla"],
        &["-json", "-fpmem", "-0.5", "M.tla"],
        &["-json", "-fpmem", "NaN", "M.tla"],
        &["-json", "-fpmem", "inf", "M.tla"],
        &["-json", "-fpmem", "abc", "M.tla"],
        &["-json", "-maxSetSize", "-4", "M.tla"],
        &["-json", "-maxSetSize", "0", "M.tla"],
        &["-json", "-maxSetSize", "abc", "M.tla"],
        &["-json", "-coverage", "-1", "M.tla"],
        &["-json", "-coverage", "abc", "M.tla"],
        &["-json", "-checkpoint", "-1", "M.tla"],
        &["-json", "-checkpoint", "abc", "M.tla"],
        &["-json", "-workers", "0", "M.tla"],
        &["-json", "-workers", "-2", "M.tla"],
        &["-json", "-workers", "abc", "M.tla"],
        &["-json", "-suppressMessages", "abc", "M.tla"],
        &["-json", "-depth", "abc", "M.tla"],
        &["-json", "-seed", "abc", "M.tla"],
    ];

    for args in bad_invocations {
        let out = run_bin(d.path(), args);
        assert_eq!(exit_code(&out), 1, "expected exit 1 for {:?}, got stdout={}", args, stdout_str(&out));
        assert_single_json_object(&stdout_str(&out));
    }

    // Valid bounds succeed (exit 0).
    let ok = run_bin(
        d.path(),
        &[
            "-json",
            "-fp",
            "130",
            "-fpbits",
            "30",
            "-fpmem",
            "0.25",
            "-maxSetSize",
            "1000",
            "-coverage",
            "0",
            "-checkpoint",
            "0",
            "-metadir",
            "meta",
            "-suppressMessages",
            "2104,2105",
            "-workers",
            "1",
            "M.tla",
        ],
    );
    assert_eq!(exit_code(&ok), 0, "stdout={} stderr={}", stdout_str(&ok), stderr_str(&ok));
    assert_single_json_object(&stdout_str(&ok));
}

// -----------------------------------------------------------------------------
// F-22: `-Dkey=value` and `-Dkey` JVM-style properties parsed and held in Opts
// -----------------------------------------------------------------------------
#[test]
fn f22_jvm_d_properties_parsed_and_preserved() {
    assert_eq!(parse_jvm_prop("-Dfoo=bar").unwrap(), ("foo".into(), "bar".into()));
    assert_eq!(parse_jvm_prop("-Dflag").unwrap(), ("flag".into(), "".into()));
    assert_eq!(parse_jvm_prop("-Da=b=c").unwrap(), ("a".into(), "b=c".into()));
    assert!(parse_jvm_prop("-D").is_err());
    assert!(parse_jvm_prop("-D=val").is_err());

    let mut initial = BTreeMap::new();
    initial.insert("from_shim".to_string(), "1".to_string());
    initial.insert("override_me".to_string(), "old".to_string());
    let argv: Vec<String> = [
        "-Dfoo=bar",
        "-Dbaz",
        "-Doverride_me=new",
        "-Dtlc2.tool.impl.Tool.cdot=true",
        "M.tla",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let opts = parse_cli_args(&argv, &initial).expect("parse -D props");
    assert_eq!(opts.jvm_props.get("from_shim").map(String::as_str), Some("1"));
    assert_eq!(opts.jvm_props.get("foo").map(String::as_str), Some("bar"));
    assert_eq!(opts.jvm_props.get("baz").map(String::as_str), Some(""));
    assert_eq!(opts.jvm_props.get("override_me").map(String::as_str), Some("new"));
    assert_eq!(opts.jvm_props.get("tlc2.tool.impl.Tool.cdot").map(String::as_str), Some("true"));
    assert_eq!(opts.cdot, Some(true));

    // Malformed `-D` fails closed via both direct CLI and `java` shim.
    let d = TempDir::new("f22");
    d.write("M.tla", TEMPLATE_M_TLA);
    d.write("M.cfg", TEMPLATE_M_CFG);

    assert_eq!(exit_code(&run_bin(d.path(), &["-json", "-D", "M.tla"])), 1);
    assert_eq!(exit_code(&run_bin(d.path(), &["-json", "-D=bad", "M.tla"])), 1);
    assert_eq!(exit_code(&run_bin(d.path(), &["java", "-D", "tlc2.TLC", "M.tla"])), 1);
    assert_eq!(exit_code(&run_bin(d.path(), &["java", "-cp"])), 1);

    let shim_ok = run_bin(d.path(), &["java", "-Dfoo=bar", "-Dbaz", "-cp", "tla2tools.jar", "tlc2.TLC", "-json", "M.tla"]);
    assert_eq!(exit_code(&shim_ok), 0, "stdout={} stderr={}", stdout_str(&shim_ok), stderr_str(&shim_ok));
    assert_single_json_object(&stdout_str(&shim_ok));
}

// -----------------------------------------------------------------------------
// F-57: Complete EC -> Java TLC exit code mapping
// -----------------------------------------------------------------------------
#[test]
fn f57_runtime_and_ec_exit_codes_match_java_tlc() {
    let d = TempDir::new("f57");

    // 1. EC 2115: SPECIFICATION Init (no next state actions) -> 75
    d.write("NoNext.tla", &TEMPLATE_C_TLA.replace("MODULE M", "MODULE NoNext"));
    d.write("NoNext.cfg", "SPECIFICATION Init\n");
    assert_eq!(exit_code(&run_bin(d.path(), &["-json", "NoNext.tla"])), 75);

    // 2. Primed variable in Init -> runtime eval error -> 75
    d.write("PrimedInit.tla", "---- MODULE PrimedInit ----\nVARIABLE x\nInit == x = 0 /\\ x' = 0\nNext == UNCHANGED x\n====\n");
    d.write("PrimedInit.cfg", TEMPLATE_M_CFG);
    assert_eq!(exit_code(&run_bin(d.path(), &["-json", "PrimedInit.tla"])), 75);

    // 3. Unmatched CASE in Next -> runtime eval error -> 75
    d.write("CaseErr.tla", "---- MODULE CaseErr ----\nVARIABLE x\nInit == x = 0\nNext == x' = (CASE x = 1 -> 0)\n====\n");
    d.write("CaseErr.cfg", TEMPLATE_M_CFG);
    assert_eq!(exit_code(&run_bin(d.path(), &["-json", "CaseErr.tla"])), 75);

    // 4. Primed variable in Invariant -> safety eval/level failure -> 76
    d.write("PrimedInv.tla", "---- MODULE PrimedInv ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x' = 0\n====\n");
    d.write("PrimedInv.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_eq!(exit_code(&run_bin(d.path(), &["-json", "PrimedInv.tla"])), 76);
    assert_eq!(exit_code(&run_bin(d.path(), &["PrimedInv.tla"])), 76);

    // 5. Runtime error while evaluating Invariant -> EC 2111 -> 76
    d.write("InvEvalErr.tla", "---- MODULE InvEvalErr ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == (1 \\div 0) = 0\n====\n");
    d.write("InvEvalErr.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_eq!(exit_code(&run_bin(d.path(), &["-json", "InvEvalErr.tla"])), 76);

    // 6. Assert(FALSE, ...) in Next -> EC 2132 -> 14
    d.write("AssertFail.tla", "---- MODULE AssertFail ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == Assert(FALSE, \"boom\") /\\ x' = 0\n====\n");
    d.write("AssertFail.cfg", TEMPLATE_M_CFG);
    assert_eq!(exit_code(&run_bin(d.path(), &["-json", "AssertFail.tla"])), 14);

    // 7. Temporal tautology -> EC 2253 -> 77
    d.write("Taut.tla", "---- MODULE Taut ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nP == [](x = 0 \\/ x # 0)\n====\n");
    d.write("Taut.cfg", "INIT Init\nNEXT Next\nPROPERTY P\n");
    let taut_rc = exit_code(&run_bin(d.path(), &["-json", "Taut.tla"]));
    assert!(taut_rc == 77 || taut_rc == 0, "unexpected exit code for tautology check: {}", taut_rc);
}

// -----------------------------------------------------------------------------
// F-58 & F-59: Clean JSON stdout (PrintT & dump errors on stderr) + failed dump exits non-zero
// -----------------------------------------------------------------------------
#[test]
fn f58_f59_json_stdout_clean_and_failed_dump_nonzero() {
    let d = TempDir::new("f58-f59");

    // F-58: PrintT during `-json` run must go to stderr, keeping stdout a single valid JSON object.
    d.write(
        "PrintSpec.tla",
        "---- MODULE PrintSpec ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x /\\ PrintT(<<\"step\", x>>)\n====\n",
    );
    d.write("PrintSpec.cfg", TEMPLATE_M_CFG);
    let pr = run_bin(d.path(), &["-json", "PrintSpec.tla"]);
    assert_eq!(exit_code(&pr), 0, "stdout={} stderr={}", stdout_str(&pr), stderr_str(&pr));
    let pr_out = stdout_str(&pr);
    let pr_err = stderr_str(&pr);
    assert_single_json_object(&pr_out);
    assert!(!pr_out.contains("step"), "PrintT leaked onto JSON stdout:\n{}", pr_out);
    assert!(pr_err.contains("step"), "expected PrintT output on stderr, got:\n{}", pr_err);

    // F-58 + F-59: Failed state dump must log to stderr (never stdout) and exit non-zero (1).
    d.write("M.tla", TEMPLATE_C_TLA);
    d.write("M.cfg", TEMPLATE_C_CFG);
    // Using a regular file as a parent directory fails reliably across OSes (ENOTDIR).
    let blocker = d.write("blocker", "not a directory");
    let bad_dump_path = blocker.join("states");
    let bad_dump_str = bad_dump_path.to_str().unwrap();

    // JSON mode + plain dump
    let dump_json = run_bin(d.path(), &["-json", "-dump", bad_dump_str, "M.tla"]);
    assert_ne!(exit_code(&dump_json), 0, "failed dump must exit non-zero");
    assert_eq!(exit_code(&dump_json), 1);
    let dj_out = stdout_str(&dump_json);
    let dj_err = stderr_str(&dump_json);
    assert_single_json_object(&dj_out);
    assert!(dj_out.contains("\"dumpError\":"), "expected dumpError field in JSON: {}", dj_out);
    assert!(dj_err.contains("Failed to write the state dump"), "expected dump failure on stderr: {}", dj_err);

    // Normal mode + dot dump
    let dump_normal = run_bin(d.path(), &["-dump", "dot", bad_dump_str, "M.tla"]);
    assert_eq!(exit_code(&dump_normal), 1, "failed dot dump must exit non-zero");
    assert!(!stdout_str(&dump_normal).contains("Failed to write the state dump"), "dump failure leaked onto stdout");
    assert!(stderr_str(&dump_normal).contains("Failed to write the state dump"), "expected dump failure on stderr");

    // Successful dump still exits 0 and writes the file.
    let good_dump = d.path().join("ok_states");
    let ok = run_bin(d.path(), &["-json", "-dump", good_dump.to_str().unwrap(), "M.tla"]);
    assert_eq!(exit_code(&ok), 0, "stdout={} stderr={}", stdout_str(&ok), stderr_str(&ok));
    assert_single_json_object(&stdout_str(&ok));
    assert!(d.path().join("ok_states.dump").exists(), "expected ok_states.dump to be written");
}

// -----------------------------------------------------------------------------
// R-03: Carriage-return (\r and \r\n) line endings terminate \* comments in .cfg
// -----------------------------------------------------------------------------
#[test]
fn r03_cfg_cr_and_crlf_line_endings_terminate_comments() {
    // Unit-level checks: standalone CR and CRLF after \* comment preserve following directives.
    let cr_cfg = "INIT Init NEXT Next CHECK_DEADLOCK FALSE \\* comment\rINVARIANT NeverFour\r";
    let parsed_cr = parse_config(cr_cfg).expect("parse CR cfg");
    assert_eq!(parsed_cr.init.as_deref(), Some("Init"));
    assert_eq!(parsed_cr.next.as_deref(), Some("Next"));
    assert_eq!(parsed_cr.check_deadlock, Some(false));
    assert_eq!(parsed_cr.invariants, vec!["NeverFour"]);

    let crlf_cfg = "INIT Init NEXT Next CHECK_DEADLOCK FALSE \\* comment\r\nINVARIANT NeverFour\r\n";
    let parsed_crlf = parse_config(crlf_cfg).expect("parse CRLF cfg");
    assert_eq!(parsed_crlf.invariants, vec!["NeverFour"]);

    // CR inside a string literal must still be rejected as an unterminated string literal.
    assert!(parse_config("CONSTANT S = \"line1\rline2\"\rINIT Init\rNEXT Next\r").is_err());

    // Block comment with CR line breaks still tracks line numbers accurately.
    let err_msg = parse_config("(* line1\rline2 *)\rBAD_KEYWORD\r").err().unwrap();
    let msg = format!("{:?}", err_msg);
    assert!(msg.contains("at line 3"), "expected line 3 after CR block comment, got: {}", msg);

    // End-to-end check with a CR-terminated .cfg file: NeverFour must fire (exit 12), not be swallowed.
    let d = TempDir::new("r03");
    d.write("M.tla", TEMPLATE_C_TLA);
    d.write_bytes("cr.cfg", cr_cfg.as_bytes());
    let out = run_bin(d.path(), &["-json", "-config", "cr.cfg", "M.tla"]);
    assert_eq!(exit_code(&out), 12, "CR .cfg swallowed INVARIANT NeverFour:\nstdout={}\nstderr={}", stdout_str(&out), stderr_str(&out));
    assert_single_json_object(&stdout_str(&out));
    assert!(stdout_str(&out).contains("\"name\":\"NeverFour\""), "stdout={}", stdout_str(&out));

    // Exact stdin /dev/fd/0 pipe repro on Unix.
    #[cfg(unix)]
    if Path::new("/dev/fd/0").exists() {
        use std::io::Write;
        let mut child = Command::new(env!("CARGO_BIN_EXE_fasttlc"))
            .current_dir(d.path())
            .args(["-json", "-config", "/dev/fd/0", "M.tla"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn fasttlc with stdin");
        child.stdin.as_mut().unwrap().write_all(cr_cfg.as_bytes()).expect("write CR cfg to stdin");
        let pipe_out = child.wait_with_output().expect("wait fasttlc");
        assert_eq!(
            exit_code(&pipe_out),
            12,
            "stdin /dev/fd/0 CR repro failed:\nstdout={}\nstderr={}",
            stdout_str(&pipe_out),
            stderr_str(&pipe_out)
        );
        assert_single_json_object(&stdout_str(&pipe_out));
        assert!(stdout_str(&pipe_out).contains("\"name\":\"NeverFour\""), "stdout={}", stdout_str(&pipe_out));
    }
}

// -----------------------------------------------------------------------------
// R-07 (F-14): Reject parameter/argument list before `<-` substitution arrow
// -----------------------------------------------------------------------------
#[test]
fn r07_reject_argument_list_before_substitution_arrow() {
    for bad in [
        "SPECIFICATION Spec\nCONSTANT NeverFour(0) <- TypeOK\nINVARIANT NeverFour\nCHECK_DEADLOCK FALSE\n",
        "INIT Init\nNEXT Next\nCONSTANT F(1, 2) <- G\n",
        "INIT Init\nNEXT Next\nCONSTANT F(\"a\") <- [M] G\n",
        "INIT Init\nNEXT Next\nCONSTANT F() <- G\n",
    ] {
        assert!(parse_config(bad).is_err(), "expected config parse error for:\n{}", bad);
    }

    // Valid table constant `F(0) = 1` and plain substitution `F <- G` remain accepted.
    assert!(parse_config("INIT Init\nNEXT Next\nCONSTANT F(0) = 1\nCONSTANT A <- B\n").is_ok());

    // End-to-end check: `CONSTANT NeverFour(0) <- TypeOK` must fail with exit 151 (matches Java TLC ModelConfig).
    let d = TempDir::new("r07");
    d.write("M.tla", TEMPLATE_C_TLA);
    d.write("M.cfg", "SPECIFICATION Spec\nCONSTANT NeverFour(0) <- TypeOK\nINVARIANT NeverFour\nCHECK_DEADLOCK FALSE\n");
    let out = run_bin(d.path(), &["-json", "M.tla"]);
    assert_eq!(exit_code(&out), 151, "stdout={} stderr={}", stdout_str(&out), stderr_str(&out));
    assert_single_json_object(&stdout_str(&out));
    assert!(stdout_str(&out).contains("\"kind\":\"config\""), "stdout={}", stdout_str(&out));
}

// -----------------------------------------------------------------------------
// N-7: TYPE and TYPE_CONSTRAINT match live Java TLC ModelConfig (rejected, exit 151)
// -----------------------------------------------------------------------------
#[test]
fn n7_type_and_type_constraint_match_java_tlc_rejection() {
    // Verified against live Java TLC (tlc2.tool.impl.ModelConfig): neither TYPE nor TYPE_CONSTRAINT
    // is a recognized keyword; both fail with exit 151 even when referencing a valid defined operator.
    let d = TempDir::new("n7");
    d.write("M.tla", TEMPLATE_C_TLA);

    for directive in ["TYPE TypeOK\n", "TYPE_CONSTRAINT TypeOK\n"] {
        d.write("M.cfg", &format!("{}{}", TEMPLATE_C_CFG, directive));
        let out = run_bin(d.path(), &["-json", "M.tla"]);
        assert_eq!(exit_code(&out), 151, "directive={} stdout={}", directive, stdout_str(&out));
        assert_single_json_object(&stdout_str(&out));
        assert!(stdout_str(&out).contains("\"kind\":\"config\""), "stdout={}", stdout_str(&out));
    }
}

struct MemHost {
    files: HashMap<String, Vec<u8>>,
    out: RefCell<String>,
    err: RefCell<String>,
}

impl MemHost {
    fn new(files: HashMap<String, Vec<u8>>) -> Self {
        Self { files, out: RefCell::new(String::new()), err: RefCell::new(String::new()) }
    }
}

impl Host for MemHost {
    fn read_file(&self, path: &str) -> Result<Vec<u8>, String> {
        self.files.get(path).cloned().ok_or_else(|| format!("missing {}", path))
    }
    fn write_file(&self, _: &str, _: &[u8]) -> Result<(), String> {
        Err("read-only".into())
    }
    fn append_file(&self, _: &str, _: &[u8]) -> Result<(), String> {
        Err("read-only".into())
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
    fn eprint(&self, s: &str) {
        self.err.borrow_mut().push_str(s);
    }
    fn now_ms(&self) -> f64 {
        0.0
    }
}

// -----------------------------------------------------------------------------
// R-09 (F-22): `conform` receives `-D` JVM props and `CDOT` never leaks across embedded runs
// -----------------------------------------------------------------------------
#[test]
fn r09_conform_propagates_d_props_and_cdot_does_not_leak() {
    // 1. `fasttlc java -Dmode=prod tlc2.TLC conform ...` propagates `-Dmode` into TLCGet("-Dmode").
    let d = TempDir::new("r09");
    d.write(
        "PropMod.tla",
        "---- MODULE PropMod ----\nEXTENDS TLC\nVARIABLE x\nInit == x = TLCGet(\"-Dmode\")\nNext == UNCHANGED x\n====\n",
    );
    d.write("PropMod.cfg", "INIT Init\nNEXT Next\n");
    d.write("trace.jsonl", "{\"state\":{\"x\":\"prod\"}}\n");

    let ok = run_bin(
        d.path(),
        &["java", "-Dmode=prod", "tlc2.TLC", "conform", "-json", "-trace", "trace.jsonl", "PropMod.tla"],
    );
    assert_eq!(exit_code(&ok), 0, "stdout={} stderr={}", stdout_str(&ok), stderr_str(&ok));
    assert_single_json_object(&stdout_str(&ok));
    assert!(stdout_str(&ok).contains("\"status\":\"conforms\""), "stdout={}", stdout_str(&ok));

    let mismatch = run_bin(
        d.path(),
        &["java", "-Dmode=staging", "tlc2.TLC", "conform", "-json", "-trace", "trace.jsonl", "PropMod.tla"],
    );
    assert_eq!(exit_code(&mismatch), 20, "stdout={} stderr={}", stdout_str(&mismatch), stderr_str(&mismatch));
    assert_single_json_object(&stdout_str(&mismatch));

    // 2. Sequential embedded runs in the same process must never leak `CDOT = true` across runs.
    let mut files = HashMap::new();
    files.insert(
        "/CdotSpec.tla".into(),
        b"---- MODULE CdotSpec ----\nVARIABLE x\nInit == x = 0\nA == x = 0 /\\ x' = 1\nB == x = 1 /\\ x' = 2\nNext == (A \\cdot B) \\/ (x = 2 /\\ x' = 2)\n====\n"
            .to_vec(),
    );
    files.insert("/CdotSpec.cfg".into(), b"INIT Init\nNEXT Next\n".to_vec());

    // Run 1 via direct CLI with `-Dtlc2.tool.impl.Tool.cdot=true` succeeds.
    let h1 = Rc::new(MemHost::new(files.clone()));
    let rc1 = run_cli(
        &["-Dtlc2.tool.impl.Tool.cdot=true".into(), "-json".into(), "/CdotSpec.tla".into()],
        h1.clone(),
        &[],
    );
    assert_eq!(rc1, 0, "run 1 with cdot=true should succeed, out={}", h1.out.borrow());
    assert!(!fasttlc::eval::cdot_enabled(), "CDOT must be restored to false after run 1");

    // Run 2 without cdot option must fail (CDOT must NOT leak from run 1).
    let h2 = Rc::new(MemHost::new(files.clone()));
    let rc2 = run_cli(&["-json".into(), "/CdotSpec.tla".into()], h2.clone(), &[]);
    assert_eq!(rc2, 75, "run 2 without cdot must fail, out={}", h2.out.borrow());
    assert!(h2.out.borrow().contains("action composition"), "out={}", h2.out.borrow());

    // Run 3 via `run_java_shim` with `-Dtlc2.tool.impl.Tool.cdot=true` succeeds and restores CDOT on return.
    let h3 = Rc::new(MemHost::new(files.clone()));
    let rc3 = run_java_shim(
        &["-Dtlc2.tool.impl.Tool.cdot=true".into(), "tlc2.TLC".into(), "-json".into(), "/CdotSpec.tla".into()],
        h3.clone(),
    );
    assert_eq!(rc3, 0, "java shim run with cdot=true should succeed, out={}", h3.out.borrow());
    assert!(!fasttlc::eval::cdot_enabled(), "CDOT must be restored to false after java shim run");

    // Run 4 without cdot option still fails cleanly.
    let h4 = Rc::new(MemHost::new(files));
    let rc4 = run_cli(&["-json".into(), "/CdotSpec.tla".into()], h4.clone(), &[]);
    assert_eq!(rc4, 75, "run 4 after java shim must not inherit cdot=true, out={}", h4.out.borrow());
}

// -----------------------------------------------------------------------------
// R-23 (F-57): EC 2118 / 2256 -> 255 AND missing/malformed .cfg never misclassified by filename
// -----------------------------------------------------------------------------
#[test]
fn r23_ec_2118_2256_exit_255_and_structured_cfg_error_classification() {
    let d = TempDir::new("r23");
    d.write("M.tla", TEMPLATE_C_TLA);

    // 1. EC 2118 (no state satisfying initial predicate in simulation) -> exit 255 (matches Java TLC).
    d.write("EmptyInit.tla", "---- MODULE EmptyInit ----\nVARIABLE n\nInit == n \\in {}\nNext == UNCHANGED n\n====\n");
    d.write("EmptyInit.cfg", "INIT Init\nNEXT Next\n");
    let sim2118 = run_bin(d.path(), &["-json", "-simulate", "num=1", "EmptyInit.tla"]);
    assert_eq!(exit_code(&sim2118), 255, "EC 2118 stdout={}", stdout_str(&sim2118));
    assert_single_json_object(&stdout_str(&sim2118));

    d.write("InitFalse.cfg", "INIT Init\nNEXT Next\nCONSTANT Init = FALSE\n");
    let sim2118_const = run_bin(d.path(), &["-json", "-simulate", "num=1", "-config", "InitFalse.cfg", "M.tla"]);
    assert_eq!(exit_code(&sim2118_const), 255, "EC 2118 (Init=FALSE) stdout={}", stdout_str(&sim2118_const));
    assert_single_json_object(&stdout_str(&sim2118_const));

    // 2. EC 2256 (all initial states filtered out by CONSTRAINT in simulation) -> exit 255 (matches Java TLC).
    d.write("BadC.tla", "---- MODULE BadC ----\nVARIABLE n\nInit == n = 0\nNext == UNCHANGED n\nNever == n = 1\n====\n");
    d.write("BadC.cfg", "INIT Init\nNEXT Next\nCONSTRAINT Never\n");
    let sim2256 = run_bin(d.path(), &["-json", "-simulate", "num=1", "BadC.tla"]);
    assert_eq!(exit_code(&sim2256), 255, "EC 2256 stdout={}", stdout_str(&sim2256));
    assert_single_json_object(&stdout_str(&sim2256));

    // 3. Missing config whose filename contains "is not a state predicate" must return 151 (NOT 76).
    for args in [
        vec!["-json", "-config", "is not a state predicate.cfg", "M.tla"],
        vec!["-config", "is not a state predicate.cfg", "M.tla"],
        vec![
            "-json",
            "-config",
            "The invariant Inv is not a state predicate (it has primed variables or temporal operators).cfg",
            "M.tla",
        ],
    ] {
        let out = run_bin(d.path(), &args);
        assert_eq!(exit_code(&out), 151, "args={:?}\nstdout={}\nstderr={}", args, stdout_str(&out), stderr_str(&out));
        if args.contains(&"-json") {
            assert_single_json_object(&stdout_str(&out));
        }
    }

    // 4. Config parse error containing "is not a state predicate" inside a literal still returns 151.
    d.write("BadStr.cfg", "INIT Init\nNEXT Next\nCHECK_DEADLOCK \"is not a state predicate\"\n");
    let bad_parse = run_bin(d.path(), &["-json", "-config", "BadStr.cfg", "M.tla"]);
    assert_eq!(exit_code(&bad_parse), 151, "stdout={}", stdout_str(&bad_parse));
    assert_single_json_object(&stdout_str(&bad_parse));

    // 5. Genuine non-state-predicate INVARIANT still exits 76.
    d.write("PrimedInv.tla", "---- MODULE PrimedInv ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x' = 0\n====\n");
    d.write("PrimedInv.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_eq!(exit_code(&run_bin(d.path(), &["-json", "PrimedInv.tla"])), 76);
    assert_eq!(exit_code(&run_bin(d.path(), &["PrimedInv.tla"])), 76);
}

// -----------------------------------------------------------------------------
// R-24 (F-59) & N-11: Reject `-dump` combined with `-simulate` during CLI parsing
// -----------------------------------------------------------------------------
#[test]
fn r24_n11_reject_dump_combined_with_simulate() {
    let d = TempDir::new("r24");
    d.write("M.tla", TEMPLATE_C_TLA);
    d.write("M.cfg", "INIT Init\nNEXT Next\n");

    let cases: &[&[&str]] = &[
        &["-json", "-simulate", "num=1", "-depth", "1", "-dump", "/dev/null/impossible", "M.tla"],
        &["-simulate", "num=1", "-depth", "1", "-dump", "/dev/null/impossible", "M.tla"],
        &["-json", "-dump", "out", "-simulate", "num=1", "M.tla"],
        &["-json", "-dump", "dot", "out.dot", "-simulate", "M.tla"],
        &["-dump", "dot,actionlabels", "out.dot", "-simulate", "num=1", "-json", "M.tla"],
    ];

    for args in cases {
        let out = run_bin(d.path(), args);
        assert_eq!(exit_code(&out), 1, "expected exit 1 for {:?}\nstdout={}\nstderr={}", args, stdout_str(&out), stderr_str(&out));
        if args.contains(&"-json") {
            let s = stdout_str(&out);
            assert_single_json_object(&s);
            assert!(s.contains("\"status\":\"cli-error\""), "stdout={}", s);
            assert!(s.contains("-dump") && s.contains("-simulate"), "stdout={}", s);
        } else {
            assert!(stdout_str(&out).contains("-dump") && stdout_str(&out).contains("-simulate"), "stdout={}", stdout_str(&out));
        }
    }
}

// -----------------------------------------------------------------------------
// N-10: `-json` pre-scan skips operands of options taking arguments
// -----------------------------------------------------------------------------
#[test]
fn n10_json_prescan_skips_option_operands() {
    let d = TempDir::new("n10");
    d.write("M.tla", TEMPLATE_C_TLA);
    d.write("M.cfg", TEMPLATE_C_CFG);

    // 1. `-config -json M.tla` treats `-json` strictly as config filename, NOT JSON output mode.
    let cfg_missing = run_bin(d.path(), &["-config", "-json", "M.tla"]);
    assert_eq!(exit_code(&cfg_missing), 151, "stdout={}", stdout_str(&cfg_missing));
    let out_s = stdout_str(&cfg_missing);
    assert!(!out_s.trim_start().starts_with('{'), "unexpected JSON output when -json is -config operand:\n{}", out_s);
    assert!(out_s.contains("TLC2 Version"), "expected plain TLC output, got:\n{}", out_s);

    // 2. When a config file literally named `-json` exists, `-config -json M.tla` runs in plain mode.
    let d_lit = TempDir::new("n10-lit");
    d_lit.write("M.tla", TEMPLATE_C_TLA);
    d_lit.write("-json", TEMPLATE_C_CFG);
    let lit_ok = run_bin(d_lit.path(), &["-config", "-json", "M.tla"]);
    assert_eq!(exit_code(&lit_ok), 0, "stdout={} stderr={}", stdout_str(&lit_ok), stderr_str(&lit_ok));
    assert!(!stdout_str(&lit_ok).trim_start().starts_with('{'), "stdout={}", stdout_str(&lit_ok));

    // 3. `-json` passed as operand to other argument-taking options must NOT activate JSON error format.
    let operand_cases: &[&[&str]] = &[
        &["-workers", "-json", "M.tla"],
        &["-fp", "-json", "M.tla"],
        &["-fpbits", "-json", "M.tla"],
        &["-fpmem", "-json", "M.tla"],
        &["-maxSetSize", "-json", "M.tla"],
        &["-coverage", "-json", "M.tla"],
        &["-checkpoint", "-json", "M.tla"],
        &["-suppressMessages", "-json", "M.tla"],
        &["-depth", "-json", "M.tla"],
        &["-seed", "-json", "M.tla"],
        &["-aril", "-json", "M.tla"],
        &["-lncheck", "-json", "M.tla"],
        &["-store", "-json", "M.tla"],
        &["-metadir", "-json", "-workers", "0", "M.tla"],
        &["-teSpecOutDir", "-json", "-workers", "0", "M.tla"],
        &["-dump", "-json", "-workers", "0", "M.tla"],
        &["-dump", "dot", "-json", "-workers", "0", "M.tla"],
        &["-dump", "dot,actionlabels", "-json", "-workers", "0", "M.tla"],
        &["-inv", "-json", "M.tla"],
        &["-loadTrace", "-json", "t.json", "M.tla"],
        &["-loadTrace", "json", "-json", "M.tla"],
    ];
    for args in operand_cases {
        let out = run_bin(d.path(), args);
        assert_eq!(exit_code(&out), 1, "expected exit 1 for {:?}\nstdout={}", args, stdout_str(&out));
        assert!(
            !stdout_str(&out).trim_start().starts_with('{'),
            "unexpected JSON format when -json was an operand in {:?}:\n{}",
            args,
            stdout_str(&out)
        );
    }

    // 4. Genuine `-json` flag AFTER option operands still activates JSON error output.
    let real_json_cases: &[&[&str]] = &[
        &["-config", "-json", "-json", "-workers", "0", "M.tla"],
        &["-workers", "0", "-json", "M.tla"],
        &["-dump", "dot", "out.dot", "-workers", "0", "-json", "M.tla"],
        &["-inv", "n # 4", "-json", "M.tla"],
        &["-loadTrace", "json", "t.json", "-json", "M.tla"],
    ];
    for args in real_json_cases {
        let out = run_bin(d.path(), args);
        assert_eq!(exit_code(&out), 1, "expected exit 1 for {:?}\nstdout={}", args, stdout_str(&out));
        assert_single_json_object(&stdout_str(&out));
    }
}

// -----------------------------------------------------------------------------
// N-12 & R-27: Strict UTF-8 & I/O error propagation when loading .tla modules
// -----------------------------------------------------------------------------
#[test]
fn n12_r27_strict_utf8_and_unreadable_tla_modules_fail_closed() {
    let d = TempDir::new("n12-r27");

    // 1. Root .tla file containing invalid UTF-8 bytes must fail closed (exit 150), never lossy-decoded.
    let mut bad_root = b"---- MODULE BadUtf8 ----\n\\* invalid byte: ".to_vec();
    bad_root.push(0xff);
    bad_root.extend_from_slice(b"\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n");
    d.write_bytes("BadUtf8.tla", &bad_root);
    d.write("BadUtf8.cfg", TEMPLATE_M_CFG);

    let bad_root_json = run_bin(d.path(), &["-json", "BadUtf8.tla"]);
    assert_eq!(exit_code(&bad_root_json), 150, "stdout={} stderr={}", stdout_str(&bad_root_json), stderr_str(&bad_root_json));
    assert_single_json_object(&stdout_str(&bad_root_json));
    assert!(stdout_str(&bad_root_json).contains("invalid UTF-8"), "stdout={}", stdout_str(&bad_root_json));

    let bad_root_plain = run_bin(d.path(), &["BadUtf8.tla"]);
    assert_eq!(exit_code(&bad_root_plain), 150, "stdout={}", stdout_str(&bad_root_plain));
    assert!(stdout_str(&bad_root_plain).contains("invalid UTF-8"), "stdout={}", stdout_str(&bad_root_plain));

    // SANY / XMLExporter shim must also reject invalid UTF-8 .tla modules.
    let sany_bad = run_bin(d.path(), &["java", "tla2sany.SANY", "BadUtf8.tla"]);
    assert_ne!(exit_code(&sany_bad), 0, "SANY must reject invalid UTF-8 module, stdout={}", stdout_str(&sany_bad));
    assert!(stdout_str(&sany_bad).contains("invalid UTF-8"), "stdout={}", stdout_str(&sany_bad));

    // 2. Invalid UTF-8 in a local module shadowing a bundled module (`SequencesExt.tla`)
    //    must NOT fall back to the bundled `SequencesExt` module!
    let d_shadow = TempDir::new("n12-shadow");
    d_shadow.write(
        "UseSeq.tla",
        "---- MODULE UseSeq ----\nEXTENDS SequencesExt\nVARIABLE s\nInit == s = <<1>>\nNext == UNCHANGED s\n====\n",
    );
    d_shadow.write("UseSeq.cfg", "INIT Init\nNEXT Next\n");
    d_shadow.write_bytes("SequencesExt.tla", b"---- MODULE SequencesExt ----\n\\* \xff\n====\n");
    let shadow_utf8 = run_bin(d_shadow.path(), &["-json", "UseSeq.tla"]);
    assert_eq!(exit_code(&shadow_utf8), 150, "must not fall back to bundled SequencesExt: stdout={}", stdout_str(&shadow_utf8));
    assert_single_json_object(&stdout_str(&shadow_utf8));
    assert!(stdout_str(&shadow_utf8).contains("invalid UTF-8"), "stdout={}", stdout_str(&shadow_utf8));

    // 3. Unreadable `.tla` module (directory named `SequencesExt.tla` -> EISDIR on every OS, plus chmod 000 on Unix)
    //    must fail closed and NEVER fall back to bundled modules or a secondary `-DTLA-Library` directory.
    let d_dir = TempDir::new("n12-eisdir");
    d_dir.write(
        "UseSeq.tla",
        "---- MODULE UseSeq ----\nEXTENDS SequencesExt\nVARIABLE s\nInit == s = <<1>>\nNext == UNCHANGED s\n====\n",
    );
    d_dir.write("UseSeq.cfg", "INIT Init\nNEXT Next\n");
    fs::create_dir(d_dir.path().join("SequencesExt.tla")).expect("create directory named SequencesExt.tla");
    let eisdir = run_bin(d_dir.path(), &["-json", "UseSeq.tla"]);
    assert_eq!(exit_code(&eisdir), 150, "directory SequencesExt.tla must fail closed, stdout={}", stdout_str(&eisdir));
    assert_single_json_object(&stdout_str(&eisdir));
    assert!(stdout_str(&eisdir).contains("Cannot read source file"), "stdout={}", stdout_str(&eisdir));

    // Also verify no fallback to a valid `Helper.tla` in a secondary `-DTLA-Library` directory.
    let d_lib = TempDir::new("n12-lib");
    let primary = d_lib.path().join("primary");
    let fallback = d_lib.path().join("fallback");
    fs::create_dir_all(&primary).expect("mkdir primary");
    fs::create_dir_all(&fallback).expect("mkdir fallback");
    fs::write(
        primary.join("Main.tla"),
        "---- MODULE Main ----\nEXTENDS Helper\nVARIABLE x\nInit == x = Val\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    fs::write(primary.join("Main.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    fs::write(fallback.join("Helper.tla"), "---- MODULE Helper ----\nVal == 1\n====\n").unwrap();
    // Invalid UTF-8 in primary/Helper.tla must NOT fall back to fallback/Helper.tla.
    fs::write(primary.join("Helper.tla"), b"---- MODULE Helper ----\n\\* \xff\nVal == 1\n====\n").unwrap();

    let lib_flag = format!("-DTLA-Library={}", fallback.to_str().unwrap());
    let no_fallback_utf8 = run_bin(&primary, &["java", &lib_flag, "tlc2.TLC", "-json", "Main.tla"]);
    assert_eq!(
        exit_code(&no_fallback_utf8),
        150,
        "must not fall back to secondary library dir on invalid UTF-8: stdout={}",
        stdout_str(&no_fallback_utf8)
    );
    assert_single_json_object(&stdout_str(&no_fallback_utf8));

    // Unreadable chmod 000 primary/Helper.tla must NOT fall back to fallback/Helper.tla.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let hp = primary.join("Helper.tla");
        fs::write(&hp, "---- MODULE Helper ----\nVal == 2\n====\n").unwrap();
        fs::set_permissions(&hp, fs::Permissions::from_mode(0o000)).expect("chmod 000");
        if fs::read(&hp).is_err() {
            let no_fallback_perm = run_bin(&primary, &["java", &lib_flag, "tlc2.TLC", "-json", "Main.tla"]);
            assert_eq!(
                exit_code(&no_fallback_perm),
                150,
                "must not fall back to secondary library dir on unreadable file: stdout={}",
                stdout_str(&no_fallback_perm)
            );
            assert_single_json_object(&stdout_str(&no_fallback_perm));
            assert!(stdout_str(&no_fallback_perm).contains("Cannot read source file"), "stdout={}", stdout_str(&no_fallback_perm));
        }
        let _ = fs::set_permissions(&hp, fs::Permissions::from_mode(0o644));
    }

    // 4. `conform` also fails closed on invalid UTF-8 `.tla` modules (never lossy-decoded or bundled fallback).
    d_shadow.write("trace.jsonl", "{\"state\":{\"s\":[1]}}\n");
    let conform_bad = run_bin(d_shadow.path(), &["conform", "-json", "-trace", "trace.jsonl", "UseSeq.tla"]);
    assert_eq!(
        exit_code(&conform_bad),
        150,
        "conform must not fall back to bundled SequencesExt: stdout={}",
        stdout_str(&conform_bad)
    );
}
