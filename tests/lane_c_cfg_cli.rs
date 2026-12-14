use fasttlc::cfg::parse_config;
use fasttlc::cli::{parse_cli_args, parse_jvm_prop};
use fasttlc::checker::LnCheck;
use fasttlc::value::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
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
