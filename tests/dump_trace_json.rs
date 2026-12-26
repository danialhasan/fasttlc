//! `-dumpTrace json FILE`: each expected file is the one Java TLC writes for the same spec, config and options.
use fasttlc::conform::{parse_json, Json};
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str, spec: &str, cfg: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("fasttlc-dump-trace-{}-{}", tag, std::process::id()));
        fs::create_dir_all(&dir).expect("create temp dir");
        fs::write(dir.join("M.tla"), spec).expect("write spec");
        fs::write(dir.join("M.cfg"), cfg).expect("write config");
        Self(dir)
    }
    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_fasttlc")).current_dir(&self.0).args(args).output().expect("spawn fasttlc")
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// The order of the fields of a JSON object has no meaning.
fn sorted(j: Json) -> Json {
    match j {
        Json::Arr(xs) => Json::Arr(xs.into_iter().map(sorted).collect()),
        Json::Obj(fs) => {
            let mut fs: Vec<(String, Json)> = fs.into_iter().map(|(k, v)| (k, sorted(v))).collect();
            fs.sort_by(|a, b| a.0.cmp(&b.0));
            Json::Obj(fs)
        }
        x => x,
    }
}

fn json(text: &str) -> Json {
    sorted(parse_json(text).ok().unwrap_or_else(|| panic!("not JSON: {}", text)))
}

/// Runs the spec in text mode, in JSON mode and with 4 workers; `expected`: the file of Java TLC, if it writes one.
fn check(tag: &str, spec: &str, cfg: &str, args: &[&str], code: i32, expected: Option<&str>) {
    let d = TempDir::new(tag, spec, cfg);
    let file = d.0.join("trace.json");
    for mode in [&[][..], &["-json"], &["-workers", "4"]] {
        let _ = fs::remove_file(&file);
        let out = d.run(&[&["-dumpTrace", "json", "trace.json"], mode, args, &["M.tla"]].concat());
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        assert_eq!(out.status.code(), Some(code), "{} {:?}: {}", tag, mode, stdout);
        let written = fs::read_to_string(&file).ok();
        assert_eq!(written.as_deref().map(json), expected.map(json), "{} {:?}", tag, mode);
        if mode == ["-json"] {
            json(&stdout);
        } else {
            assert_eq!(stdout.contains("\"CounterExample written: trace.json\"\n"), expected.is_some(), "{} {:?}: {}", tag, mode, stdout);
        }
    }
}

#[test]
fn invariant() {
    check(
        "inv",
        r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
P == x < 3
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT P\n",
        &[],
        12,
        Some(
            r#"{"counterexample":{"action":[[[1,{"x":0}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":18,"module":"M"}},[2,{"x":1}]],[[2,{"x":1}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":18,"module":"M"}},[3,{"x":2}]],[[3,{"x":2}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":18,"module":"M"}},[4,{"x":3}]]],"state":[[1,{"x":0}],[2,{"x":1}],[3,{"x":2}],[4,{"x":3}]]},"vars":["x"]}"#,
        ),
    );
}

#[test]
fn initial_state() {
    check(
        "initviol",
        r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
P == x > 3
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT P\n",
        &[],
        12,
        Some(
            r#"{"counterexample":{"action":[],"state":[[1,{"x":0}]]},"vars":["x"]}"#,
        ),
    );
}

#[test]
fn deadlock() {
    check(
        "dead",
        r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
"#,
        "INIT Init\nNEXT Next\n",
        &[],
        11,
        Some(
            r#"{"counterexample":{"action":[[[1,{"x":0}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":27,"module":"M"}},[2,{"x":1}]],[[2,{"x":1}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":27,"module":"M"}},[3,{"x":2}]]],"state":[[1,{"x":0}],[2,{"x":1}],[3,{"x":2}]]},"vars":["x"]}"#,
        ),
    );
}

#[test]
fn action_property() {
    check(
        "aprop",
        r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
P == [][x < 2]_x
====
"#,
        "INIT Init\nNEXT Next\nPROPERTY P\n",
        &[],
        13,
        Some(
            r#"{"counterexample":{"action":[[[1,{"x":0}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":18,"module":"M"}},[2,{"x":1}]],[[2,{"x":1}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":18,"module":"M"}},[3,{"x":2}]],[[3,{"x":2}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":18,"module":"M"}},[4,{"x":3}]]],"state":[[1,{"x":0}],[2,{"x":1}],[3,{"x":2}],[4,{"x":3}]]},"vars":["x"]}"#,
        ),
    );
}

#[test]
fn action_parameters_and_model_values() {
    check(
        "params",
        r#"---- MODULE M ----
EXTENDS Naturals
CONSTANT N
VARIABLES x, y
Init == x = [n \in N |-> 0] /\ y = {}
Act(n, k) == x' = [x EXCEPT ![n] = @ + k] /\ y' = y \cup {<<n, k>>}
Next == \E n \in N, k \in 1..2 : Act(n, k)
P == \A n \in N : x[n] < 3
====
"#,
        "CONSTANT N = {n2, n1}\nINIT Init\nNEXT Next\nINVARIANT P\n",
        &[],
        12,
        Some(
            r#"{"counterexample":{"action":[[[1,{"x":{"n2":0,"n1":0},"y":[]}],{"name":"Act","location":{"beginLine":6,"beginColumn":14,"endLine":6,"endColumn":67,"module":"M"},"context":{"n":"n2","k":1},"parameters":["n","k"]},[2,{"x":{"n2":1,"n1":0},"y":[["n2",1]]}]],[[2,{"x":{"n2":1,"n1":0},"y":[["n2",1]]}],{"name":"Act","location":{"beginLine":6,"beginColumn":14,"endLine":6,"endColumn":67,"module":"M"},"context":{"n":"n2","k":2},"parameters":["n","k"]},[3,{"x":{"n2":3,"n1":0},"y":[["n2",1],["n2",2]]}]]],"state":[[1,{"x":{"n2":0,"n1":0},"y":[]}],[2,{"x":{"n2":1,"n1":0},"y":[["n2",1]]}],[3,{"x":{"n2":3,"n1":0},"y":[["n2",1],["n2",2]]}]]},"vars":["x","y"]}"#,
        ),
    );
}

#[test]
fn liveness_back_to_state() {
    check(
        "lasso",
        r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Up == x < 3 /\ x' = x + 1
Back == x = 3 /\ x' = 1
Next == Up \/ Back
Spec == Init /\ [][Next]_x /\ WF_x(Next)
L == <>(x = 5)
====
"#,
        "SPECIFICATION Spec\nPROPERTY L\n",
        &[],
        13,
        Some(
            r#"{"counterexample":{"action":[[[1,{"x":0}],{"name":"Up","location":{"beginLine":5,"beginColumn":7,"endLine":5,"endColumn":25,"module":"M"}},[2,{"x":1}]],[[2,{"x":1}],{"name":"Up","location":{"beginLine":5,"beginColumn":7,"endLine":5,"endColumn":25,"module":"M"}},[3,{"x":2}]],[[3,{"x":2}],{"name":"Up","location":{"beginLine":5,"beginColumn":7,"endLine":5,"endColumn":25,"module":"M"}},[4,{"x":3}]],[[4,{"x":3}],{"name":"Back","location":{"beginLine":6,"beginColumn":9,"endLine":6,"endColumn":23,"module":"M"}},[2,{"x":1}]]],"state":[[1,{"x":0}],[2,{"x":1}],[3,{"x":2}],[4,{"x":3}]]},"vars":["x"]}"#,
        ),
    );
}

#[test]
fn liveness_stuttering() {
    check(
        "stut",
        r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x < 2 /\ x' = x + 1
Leap == x = 7 /\ x' = 0
Next == Inc \/ Leap
Spec == Init /\ [][Next]_x /\ WF_x(Next)
L == <>(x = 5)
====
"#,
        "SPECIFICATION Spec\nPROPERTY L\n",
        &["-deadlock"],
        13,
        Some(
            r#"{"counterexample":{"action":[[[1,{"x":0}],{"name":"Inc","location":{"beginLine":5,"beginColumn":8,"endLine":5,"endColumn":26,"module":"M"}},[2,{"x":1}]],[[2,{"x":1}],{"name":"Inc","location":{"beginLine":5,"beginColumn":8,"endLine":5,"endColumn":26,"module":"M"}},[3,{"x":2}]],[[3,{"x":2}],{"name":"Inc","location":{"beginLine":5,"beginColumn":8,"endLine":5,"endColumn":26,"module":"M"}},[3,{"x":2}]]],"state":[[1,{"x":0}],[2,{"x":1}],[3,{"x":2}]]},"vars":["x"]}"#,
        ),
    );
}

#[test]
fn liveness_stuttering_in_the_initial_state() {
    check(
        "stut0",
        r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
L == <>(x = 1)
====
"#,
        "SPECIFICATION Spec\nPROPERTY L\n",
        &[],
        13,
        Some(
            r#"{"counterexample":{"action":[[[1,{"x":0}],{"name":"UnnamedAction","location":{"beginLine":0,"beginColumn":0,"endLine":0,"endColumn":0,"module":"--TLA+ BUILTINS--"}},[1,{"x":0}]]],"state":[[1,{"x":0}]]},"vars":["x"]}"#,
        ),
    );
}

#[test]
fn alias() {
    check(
        "alias",
        r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
P == x < 2
Al == [double |-> 2 * x, x |-> x]
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT P\nALIAS Al\n",
        &[],
        12,
        Some(
            r#"{"counterexample":{"action":[[[1,{"double":0,"x":0}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":18,"module":"M"}},[2,{"double":2,"x":1}]],[[2,{"double":2,"x":1}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":18,"module":"M"}},[3,{"double":4,"x":2}]]],"state":[[1,{"double":0,"x":0}],[2,{"double":2,"x":1}],[3,{"double":4,"x":2}]]},"vars":["x","double"]}"#,
        ),
    );
}

#[test]
fn simulation() {
    check(
        "sim",
        r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
P == x < 3
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT P\n",
        &["-simulate", "-seed", "1"],
        12,
        Some(
            r#"{"counterexample":{"action":[[[1,{"x":0}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":18,"module":"M"}},[2,{"x":1}]],[[2,{"x":1}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":18,"module":"M"}},[3,{"x":2}]],[[3,{"x":2}],{"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":18,"module":"M"}},[4,{"x":3}]]],"state":[[1,{"x":0}],[2,{"x":1}],[3,{"x":2}],[4,{"x":3}]]},"vars":["x"]}"#,
        ),
    );
}

#[test]
fn no_file_without_a_counterexample() {
    check(
        "ok",
        r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
====
"#,
        "INIT Init\nNEXT Next\n",
        &[],
        0,
        None,
    );
}

#[test]
fn no_file_after_an_evaluation_error() {
    check(
        "evalerr",
        r#"---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = <<1, 2>>
Next == x' = Tail(x)
P == Head(x) > 0
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT P\n",
        &[],
        76,
        None,
    );
}

#[test]
fn no_file_for_a_false_assumption() {
    check(
        "assume",
        r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
ASSUME FALSE
Init == x = 0
Next == x' = x
====
"#,
        "INIT Init\nNEXT Next\n",
        &[],
        10,
        None,
    );
}

#[test]
fn bad_operands_and_unwritable_file() {
    let d = TempDir::new("errors", "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nP == x < 3\n====\n", "INIT Init\nNEXT Next\nINVARIANT P\n");
    for (args, message) in [
        (&["-dumpTrace"][..], "A format and a file name for dumping traces required."),
        (&["-dumpTrace", "json"], "A format and a file name for dumping traces required."),
        (&["-dumpTrace", "xml", "t.xml", "M.tla"], "the -dumpTrace format xml is not supported by fasttlc (expected json)."),
    ] {
        let out = d.run(args);
        assert_eq!(out.status.code(), Some(1), "{:?}", args);
        assert!(String::from_utf8_lossy(&out.stdout).contains(message), "{:?}", args);
    }

    // as in TLC the option and the format are not case-sensitive, and the last file wins
    let out = d.run(&["-dumptrace", "JSON", "a.json", "-dumpTrace", "json", "b.json", "M.tla"]);
    assert_eq!(out.status.code(), Some(12));
    assert!(!d.0.join("a.json").exists() && d.0.join("b.json").exists());

    // the exit status is still that of the violation
    for mode in [&[][..], &["-simulate"]] {
        let out = d.run(&[&["-json", "-dumpTrace", "json", "M.tla/t.json"], mode, &["M.tla"]].concat());
        assert_eq!(out.status.code(), Some(12));
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("\"dumpError\":\"Failed to write the counterexample: "), "{}", stdout);
        json(&stdout);
    }
}
