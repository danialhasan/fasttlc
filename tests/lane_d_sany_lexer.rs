//! Integration tests for Lane D: lexer literal/escape integrity, model config validation,
//! unified SANY resolution/scope/arity/instance/theorem/@ checks, and compositional TLA+ level checking.
use fasttlc::cli::run_cli;
use fasttlc::host::{Host, HostRef};
use fasttlc::intern::name;
use fasttlc::modules::{def_level, leak, Def, Loader, StrictSanyGuard};
use fasttlc::stdlib::{build_stdlib, global_defs};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

struct MemHost {
    files: HashMap<String, Vec<u8>>,
    out: RefCell<String>,
}

impl MemHost {
    fn from_files(entries: &[(&str, &str)]) -> Rc<Self> {
        let mut files = HashMap::new();
        for (k, v) in entries {
            files.insert((*k).to_string(), v.as_bytes().to_vec());
        }
        Rc::new(Self { files, out: RefCell::new(String::new()) })
    }
}

impl Host for MemHost {
    fn read_file(&self, path: &str) -> Result<Vec<u8>, String> {
        self.files.get(path).cloned().ok_or_else(|| format!("missing {path}"))
    }
    fn write_file(&self, _: &str, _: &[u8]) -> Result<(), String> {
        Err("read-only test host".into())
    }
    fn append_file(&self, _: &str, _: &[u8]) -> Result<(), String> {
        Err("read-only test host".into())
    }
    fn exists(&self, path: &str) -> bool {
        self.files.contains_key(path)
    }
    fn env(&self) -> Vec<(String, String)> {
        vec![]
    }
    fn exec(&self, _: &[String], _: Option<&[(String, String)]>) -> Result<(i32, String, String), String> {
        Err("exec disabled".into())
    }
    fn print(&self, s: &str) {
        self.out.borrow_mut().push_str(s);
    }
    fn now_ms(&self) -> f64 {
        0.0
    }
}

fn run_spec(name_str: &str, tla: &str, cfg: &str, extra_files: &[(&str, &str)], extra_args: &[&str]) -> (i32, String) {
    let tla_path = format!("/{name_str}.tla");
    let cfg_path = format!("/{name_str}.cfg");
    let mut entries: Vec<(&str, &str)> = extra_files.to_vec();
    entries.push((&tla_path, tla));
    entries.push((&cfg_path, cfg));
    let host = MemHost::from_files(&entries);
    let href: HostRef = host.clone();
    let mut argv: Vec<String> = extra_args.iter().map(|s| (*s).to_string()).collect();
    argv.extend(["-workers".into(), "1".into(), "-config".into(), cfg_path, tla_path]);
    let rc = run_cli(&argv, href, &[]);
    let txt = host.out.borrow().clone();
    (rc, txt)
}

fn assert_both_modes(name_str: &str, tla: &str, cfg: &str, extra_files: &[(&str, &str)], want: i32) {
    let (rc_def, out_def) = run_spec(name_str, tla, cfg, extra_files, &[]);
    assert_eq!(rc_def, want, "[default] case {name_str}: expected rc={want}, got {rc_def}:\n{out_def}");
    let (rc_str, out_str) = run_spec(name_str, tla, cfg, extra_files, &["--strict-sany"]);
    assert_eq!(rc_str, want, "[--strict-sany] case {name_str}: expected rc={want}, got {rc_str}:\n{out_str}");
}

fn tmpl_m(mod_name: &str, ext: &str, body: &str) -> String {
    let ext_line = if ext.is_empty() { String::new() } else { format!("EXTENDS {ext}\n") };
    format!("---- MODULE {mod_name} ----\n{ext_line}VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n{body}\n====\n")
}

const CFG_B: &str = "INIT Init\nNEXT Next\n";
const CFG_I: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn f08_requires_behavior_when_variables_exist() {
    let tla = "---- MODULE F08Mod ----\nEXTENDS Naturals\nVARIABLE n\nInit == n = 0\nNext == n < 3 /\\ n' = n + 1\nNeverTwo == n /= 2\n====\n";
    assert_both_modes("F08Mod", tla, "INVARIANT NeverTwo\n", &[], 151);
    assert_both_modes("F08Mod", tla, "", &[], 151);
    assert_both_modes("F08Mod", tla, "INIT Init\n", &[], 151);

    // Constant-only module (no VARIABLE) with empty config remains legal (checks assumptions only).
    let const_mod = "---- MODULE F08Const ----\nASSUME TRUE\n====\n";
    assert_both_modes("F08Const", const_mod, "", &[], 0);
}

#[test]
fn f14_cfg_operator_substitution_arity_validation() {
    assert_both_modes("F14Op", &tmpl_m("F14Op", "", "F(a) == a\nG == TRUE"), &format!("{CFG_B}CONSTANT F <- G\n"), &[], 151);
    assert_both_modes("F14ConstOp", &tmpl_m("F14ConstOp", "", "CONSTANT F(_)\nG == TRUE"), &format!("{CFG_B}CONSTANT F <- G\n"), &[], 151);
    assert_both_modes("F14TableArity", &tmpl_m("F14TableArity", "", "CONSTANT F(_)"), &format!("{CFG_B}CONSTANT F(1, 2) = 3\n"), &[], 151);
    assert_both_modes("F14MatchOk", &tmpl_m("F14MatchOk", "", "F(a) == a\nG(b) == b"), &format!("{CFG_B}CONSTANT F <- G\n"), &[], 0);
}

#[test]
fn f15_cyclic_and_chained_cfg_overrides_rejected_without_hanging() {
    let tla = "---- MODULE F15Mod ----\nVARIABLE x\nA == x = 0\nB == x = 1\nC == x = 0\nInit == x = 0\nNext == UNCHANGED x\n====\n";
    assert_both_modes("F15Mod", tla, "INIT Init\nNEXT Next\nINVARIANT A\nCONSTANTS\nA <- B\nB <- A\n", &[], 151);
    assert_both_modes("F15Mod", tla, "INIT Init\nNEXT Next\nINVARIANT A\nCONSTANT A <- A\n", &[], 151);
    assert_both_modes("F15Mod", tla, "INIT Init\nNEXT Next\nINVARIANT A\nCONSTANTS\nA <- B\nB <- C\n", &[], 151);
    assert_both_modes("F15Mod", tla, "INIT Init\nNEXT Next\nINVARIANT A\nCONSTANTS\nB <- C\nA <- B\n", &[], 151);

    // Defensive Rust-level cycle guard on Def::resolved_chain and def_level.
    let d1 = leak(Def::new(name("Cycle1"), vec![], None, name("M"), false, [0; 4]));
    let d2 = leak(Def::new(name("Cycle2"), vec![], None, name("M"), false, [0; 4]));
    d1.over.set(Some(d2));
    d2.over.set(Some(d1));
    assert_eq!(def_level(d1), 0);
}

#[test]
fn f32_and_f55_lexer_literal_and_escape_integrity() {
    // F-32: reject decimal literals and out-of-range integer / radix literals
    assert_both_modes("F32DecInv", &tmpl_m("F32DecInv", "", "Inv == x = 0 /\\ 1.9 = 1"), CFG_I, &[], 151);
    assert_both_modes("F32DecUnused", &tmpl_m("F32DecUnused", "", "Unused == 0.5"), CFG_B, &[], 151);
    assert_both_modes("F32IntOvf", &tmpl_m("F32IntOvf", "", "Inv == x = 0 /\\ 2147483648 = 2147483648"), CFG_I, &[], 151);
    assert_both_modes("F32HexOvf", &tmpl_m("F32HexOvf", "", "Unused == \\h80000000"), CFG_B, &[], 151);
    assert_both_modes("F32BinOvf", &tmpl_m("F32BinOvf", "", "Unused == \\b10000000000000000000000000000000"), CFG_B, &[], 151);
    assert_both_modes("F32OctOvf", &tmpl_m("F32OctOvf", "", "Unused == \\o20000000000"), CFG_B, &[], 151);
    // Positive controls: i32::MAX, hex max, and range operator 1..10
    assert_both_modes("F32MaxOk", &tmpl_m("F32MaxOk", "Naturals", "Inv == \\h7fffffff = 2147483647 /\\ x \\in 0..10"), CFG_I, &[], 0);

    // F-55: reject unknown string escapes and unterminated strings; accept valid TLA+ escapes
    assert_both_modes("F55BadQ", &tmpl_m("F55BadQ", "", "Bad == \"\\q\"\nInv == x = 0 /\\ Bad = \"q\""), CFG_I, &[], 150);
    assert_both_modes("F55BadA", &tmpl_m("F55BadA", "", "Bad == \"\\a\""), CFG_B, &[], 150);
    assert_both_modes("F55Unterm", "---- MODULE F55Unterm ----\nVARIABLE x\nBad == \"abc\n====\n", CFG_B, &[], 150);
    assert_both_modes("F55ValidEsc", &tmpl_m("F55ValidEsc", "", "Ok == \"\\\"\\\\\\t\\n\\f\\r\""), CFG_B, &[], 0);
}

#[test]
fn f45_binder_and_parameter_scope_collisions_in_all_modes() {
    let cases = [
        ("F45ParamShadowVar", "F(x) == x"),
        ("F45ParamDup", "F(a, a) == a"),
        ("F45ExistsShadow", "Bad == \\E x \\in {0} : TRUE"),
        ("F45ForallDup", "Bad == \\A a, a \\in {0} : TRUE"),
        ("F45QuantCrossGroupDup", "Bad == \\E a \\in {0}, a \\in {1} : TRUE"),
        ("F45ChooseShadow", "Bad == CHOOSE x : TRUE"),
        ("F45SetFilterShadow", "Bad == {x \\in {1} : TRUE}"),
        ("F45SetMapDup", "Bad == {a : a \\in {0}, a \\in {1}}"),
        ("F45RecFnShadow", "F[x \\in {0}] == x"),
        ("F45FnDefDup", "Bad == [a \\in {0}, a \\in {1} |-> a]"),
        ("F45TQuantShadow", "Bad == \\AA x : TRUE"),
        ("F45TQuantDup", "Bad == \\AA a, a : TRUE"),
        ("F45LetShadow", "Bad == LET x == 1 IN x = 1"),
        ("F45LambdaShadow", "Apply(F(_), v) == F(v)\nBad == Apply(LAMBDA x : x, 1)"),
        ("F45LambdaDup", "Apply(F(_,_), u, v) == F(u, v)\nBad == Apply(LAMBDA a, a : a, 1, 2)"),
    ];
    for (name_str, body) in cases {
        assert_both_modes(name_str, &tmpl_m(name_str, "", body), CFG_B, &[], 150);
    }
}

#[test]
fn f46_local_and_higher_order_arity_validation() {
    let bad_cases = [
        ("F46Param0Call", "", "F(a) == a(1)"),
        ("F46Param1Call2", "", "F(H(_)) == H(0, 1)"),
        ("F46Param1Bare", "", "F(H(_)) == H"),
        ("F46LetArity", "", "Bad == LET A(b) == b IN A(1, 2)"),
        ("F46LetBareOp", "", "Bad == LET A(b) == b IN A"),
        ("F46HoPassInt", "", "F(G(_)) == G(1)\nBad == F(1)"),
        ("F46HoWrongArity", "", "G(a, b) == a\nF(H(_)) == H(0)\nBad == F(G)"),
        ("F46HoParamWrongArity", "", "F(H(_)) == H(0)\nG(K(_, _)) == F(K)"),
        ("F46LetHoWrongArity", "", "Apply(F(_), v) == F(v)\nBad == LET G(a, b) == a IN Apply(G, 1)"),
        ("F46SelectSeqArity2", "Naturals, Sequences", "Bad == SelectSeq(<<1, 2>>, <)"),
        ("F46SortSeqArity1", "Naturals, TLC", "Pos(a) == a > 0\nBad == SortSeq(<<1, 2>>, Pos)"),
        ("F46BagOfAllArity2", "Naturals, Bags", "Bad == BagOfAll(+, <<1>>)"),
    ];
    for (name_str, ext, body) in bad_cases {
        assert_both_modes(name_str, &tmpl_m(name_str, ext, body), CFG_B, &[], 150);
    }
    // Positive controls
    assert_both_modes("F46HoParamOk", &tmpl_m("F46HoParamOk", "", "F(H(_)) == H(0)\nG(K(_)) == F(K)"), CFG_B, &[], 0);
    assert_both_modes("F46LetHoOk", &tmpl_m("F46LetHoOk", "", "Apply(F(_), v) == F(v)\nOk == LET G(a) == a IN Apply(G, 1)"), CFG_B, &[], 0);
}

#[test]
fn f47_let_recursive_duplicate_and_forward_ref_validation() {
    let bad_cases = [
        ("F47LetDup", "", "Bad == LET A == 0\n  A == 1\nIN A"),
        ("F47LetSelfRec", "", "Bad == LET A == A IN A"),
        ("F47LetFwdRef", "", "Bad == LET A == B\n  B == 1\nIN A"),
        ("F47LetRecArity", "", "Bad == LET RECURSIVE F(_)\n  F == 1\nIN F = 0"),
        ("F47LetRecDup", "", "Bad == LET RECURSIVE F(_), F(_)\n  F(a) == a\nIN F(1)"),
        ("F47LetEmpty", "", "Bad == LET IN 0"),
        ("F47TopRecDup", "", "RECURSIVE F, F\nF == 1"),
        ("F47TopRecArity", "", "RECURSIVE F(_)\nF(a, b) == a"),
    ];
    for (name_str, ext, body) in bad_cases {
        assert_both_modes(name_str, &tmpl_m(name_str, ext, body), CFG_B, &[], 150);
    }
    // Valid LET RECURSIVE (self and mutual)
    assert_both_modes(
        "F47LetRecOk",
        &tmpl_m("F47LetRecOk", "Naturals", "Inv == LET RECURSIVE F(_)\n  F(n) == IF n = 0 THEN 0 ELSE F(n - 1)\nIN F(2) = 0"),
        CFG_I,
        &[],
        0,
    );
}

#[test]
fn f48_unified_instance_substitution_validation() {
    let mod_const = ("/A.tla", "---- MODULE A ----\nCONSTANT C\nP == C\n====\n");
    let mod_op = ("/A.tla", "---- MODULE A ----\nCONSTANT C(_)\nP == C(TRUE)\n====\n");
    let mod_empty = ("/A.tla", "---- MODULE A ----\nP == TRUE\n====\n");
    let mod_var = ("/A.tla", "---- MODULE A ----\nVARIABLE v\nQ == v = 0\n====\n");
    let mod_prime = ("/A.tla", "---- MODULE A ----\nCONSTANT C\nP == C'\n====\n");

    assert_both_modes("F48DupTop", &tmpl_m("F48DupTop", "", "I == INSTANCE A WITH C <- TRUE, C <- FALSE"), CFG_B, &[mod_const], 150);
    assert_both_modes("F48DupLet", &tmpl_m("F48DupLet", "", "Bad == LET I == INSTANCE A WITH C <- TRUE, C <- FALSE IN I!P"), CFG_B, &[mod_const], 150);
    assert_both_modes("F48ArityTop", &tmpl_m("F48ArityTop", "", "I == INSTANCE A WITH C <- x"), CFG_B, &[mod_op], 150);
    assert_both_modes("F48ArityLet", &tmpl_m("F48ArityLet", "", "Bad == LET I == INSTANCE A WITH C <- x IN I!P"), CFG_B, &[mod_op], 150);
    assert_both_modes("F48UnkLet", &tmpl_m("F48UnkLet", "", "Bad == LET I == INSTANCE A WITH D <- TRUE IN I!P"), CFG_B, &[mod_empty], 150);
    assert_both_modes("F48VarPrimedTop", &tmpl_m("F48VarPrimedTop", "", "I == INSTANCE A WITH v <- x'"), CFG_B, &[mod_var], 150);
    assert_both_modes("F48VarPrimedLet", &tmpl_m("F48VarPrimedLet", "", "Bad == LET I == INSTANCE A WITH v <- x' IN I!Q"), CFG_B, &[mod_var], 150);
    assert_both_modes("F48VarParamPrimed", &tmpl_m("F48VarParamPrimed", "", "P(a) == INSTANCE A WITH v <- a\nBad == P(x')!Q"), CFG_B, &[mod_var], 150);
    assert_both_modes("F48ConstPrimed", &tmpl_m("F48ConstPrimed", "", "I == INSTANCE A WITH C <- x'"), CFG_B, &[mod_prime], 150);
    // Valid state-level substitution for unprimed CONSTANT
    assert_both_modes("F48ConstStateOk", &tmpl_m("F48ConstStateOk", "", "I == INSTANCE A WITH C <- x"), CFG_B, &[mod_const], 0);
}

#[test]
fn f49_theorem_and_proof_reference_resolution() {
    assert_both_modes("F49NamedMissing", &tmpl_m("F49NamedMissing", "", "THEOREM Proof == Missing"), CFG_B, &[], 150);
    assert_both_modes("F49UnnamedMissing", &tmpl_m("F49UnnamedMissing", "", "THEOREM Missing"), CFG_B, &[], 150);
    assert_both_modes("F49LemmaMissing", &tmpl_m("F49LemmaMissing", "", "LEMMA Missing"), CFG_B, &[], 150);
    assert_both_modes("F49CorMissing", &tmpl_m("F49CorMissing", "", "COROLLARY Missing"), CFG_B, &[], 150);
    assert_both_modes("F49PropMissing", &tmpl_m("F49PropMissing", "", "PROPOSITION Missing"), CFG_B, &[], 150);
    assert_both_modes("F49ProofByMissing", &tmpl_m("F49ProofByMissing", "", "THEOREM TRUE\nPROOF BY Missing"), CFG_B, &[], 150);
    assert_both_modes("F49ProofByDefMissing", &tmpl_m("F49ProofByDefMissing", "", "THEOREM TRUE\nPROOF BY DEF Missing"), CFG_B, &[], 150);
    assert_both_modes("F49AssumeProveMissing", &tmpl_m("F49AssumeProveMissing", "", "THEOREM ASSUME TRUE PROVE Missing"), CFG_B, &[], 150);
    assert_both_modes("F49ThmLevelErr", &tmpl_m("F49ThmLevelErr", "", "THEOREM T == (x')'"), CFG_B, &[], 150);
    assert_both_modes("F49AssumeProveOk", &tmpl_m("F49AssumeProveOk", "", "THEOREM T == ASSUME NEW S, NEW y \\in S PROVE y \\in S\nTHEOREM TRUE PROOF BY T"), CFG_B, &[], 0);
}

#[test]
fn f50_and_f51_except_at_and_case_guards() {
    // F-50: @ context stack
    assert_both_modes("F50BareAt", &tmpl_m("F50BareAt", "", "Bad == @"), CFG_B, &[], 150);
    assert_both_modes("F50BaseAt", &tmpl_m("F50BaseAt", "", "Bad == [@ EXCEPT ![1] = 0]"), CFG_B, &[], 150);
    assert_both_modes("F50PathAt", &tmpl_m("F50PathAt", "", "Bad == [x EXCEPT ![@] = 1]"), CFG_B, &[], 150);
    assert_both_modes("F50NestedPathAtOk", &tmpl_m("F50NestedPathAtOk", "", "Ok == [x EXCEPT ![1] = [x EXCEPT ![@] = 2]]"), CFG_B, &[], 0);
    assert_both_modes("F50LetAtOk", &tmpl_m("F50LetAtOk", "", "Ok == [x EXCEPT ![1] = LET a == @ IN a]"), CFG_B, &[], 0);
    assert_both_modes("F50AtPrimeOnAction", &tmpl_m("F50AtPrimeOnAction", "", "Bad == [x' EXCEPT ![1] = @']"), CFG_B, &[], 150);
    assert_both_modes("F50AtPrimeParam", &tmpl_m("F50AtPrimeParam", "", "F(a) == [a EXCEPT ![1] = @']\nBad == F(x')"), CFG_B, &[], 150);

    // F-51: CASE requires >= 1 guarded arm before OTHER
    assert_both_modes("F51OtherOnly", &tmpl_m("F51OtherOnly", "", "Bad == CASE OTHER -> 2"), CFG_B, &[], 150);
    assert_both_modes("F51GuardedOk", &tmpl_m("F51GuardedOk", "", "Inv == (CASE x = 0 -> 1 [] OTHER -> 2) = 1"), CFG_I, &[], 0);
}

#[test]
fn f52_f53_f54_compositional_level_checking() {
    // F-52: ASSUME and AXIOM must be level 0 (Constant)
    assert_both_modes("F52AssumeVar", &tmpl_m("F52AssumeVar", "", "ASSUME TRUE \\/ x = 0"), CFG_B, &[], 150);
    assert_both_modes("F52AssumePrime", &tmpl_m("F52AssumePrime", "", "ASSUME TRUE \\/ x' = 0"), CFG_B, &[], 150);
    assert_both_modes("F52AssumeTemp", &tmpl_m("F52AssumeTemp", "", "ASSUME TRUE \\/ []TRUE"), CFG_B, &[], 150);
    assert_both_modes("F52AxiomVar", &tmpl_m("F52AxiomVar", "", "AXIOM TRUE \\/ x = 0"), CFG_B, &[], 150);
    // Constant AXIOM is not evaluated at runtime by TLC (matches SpecProcessor.assumptionIsAxiom)
    assert_both_modes("F52AxiomConstOk", &tmpl_m("F52AxiomConstOk", "", "AXIOM FALSE"), CFG_B, &[], 0);

    // F-53: priming level constraints (direct, parameterized, chained, recursive, higher-order, LET)
    let f53_bad = [
        ("F53DoublePrime", "Bad == (x')'"),
        ("F53PrimeTemp", "Bad == ([]TRUE)'"),
        ("F53ParamPrime", "F(a) == a'\nBad == F(x')"),
        ("F53ChainPrime", "F(a) == a'\nG(b) == F(b)\nBad == G(x')"),
        ("F53RecPrime", "RECURSIVE F(_)\nF(a) == F(a)'"),
        ("F53RecPassPrime", "RECURSIVE F(_)\nF(a) == F(a')"),
        ("F53LambdaHoPrime", "Apply(F(_), v) == F(v)\nBad == Apply(LAMBDA a : a', x')"),
        ("F53OpParamHoPrime", "F(H(_)) == H(x)'\nG(a) == a'\nBad == F(G)"),
        ("F53LetActPrime", "Bad == (LET a == x' IN a)'"),
        ("F53LetCapParamPrime", "F(a) == LET b == a IN b'\nBad == F(x')"),
        ("F53LetOpCapParamPrime", "F(a0, a1) == LET G(b) == a1' IN G(1)\nBad == F(0, x')"),
        ("F53LetRecPrime", "Bad == LET RECURSIVE F(_)\n  F(a) == F(a)'\nIN F(x)"),
        ("F53UnchangedAct", "Bad == UNCHANGED (x')"),
        ("F53TQuantDoublePrime", "Bad == \\EE y : (y')'"),
    ];
    for (name_str, body) in f53_bad {
        assert_both_modes(name_str, &tmpl_m(name_str, "", body), CFG_B, &[], 150);
    }
    // Positive controls for F-53
    assert_both_modes("F53ConstPrimeOk", &tmpl_m("F53ConstPrimeOk", "", "Ok == 1'"), CFG_B, &[], 0);
    assert_both_modes("F53EnabledPrimeOk", &tmpl_m("F53EnabledPrimeOk", "", "Ok == (ENABLED (x' = x))'"), CFG_B, &[], 0);
    assert_both_modes("F53LetOpOtherParamOk", &tmpl_m("F53LetOpOtherParamOk", "", "F(a0, a1) == LET G(b) == a1' IN G(x')\nOk == F(x', x)"), CFG_B, &[], 0);

    // F-54: temporal/action/fairness combinations
    let f54_bad = [
        ("F54EnabledTemp", "Bad == ENABLED []TRUE"),
        ("F54WfTemp", "Bad == WF_x([]TRUE)"),
        ("F54SfTemp", "Bad == SF_x([]TRUE)"),
        ("F54WfSubTemp", "Bad == WF_([]TRUE)(TRUE)"),
        ("F54WfSubAct", "Bad == WF_(x')(TRUE)"),
        ("F54BoxAngle", "Bad == []<<x' = x>>_x"),
        ("F54DiamondBox", "Bad == <>[x' = x]_x"),
        ("F54BoxNamedAct", "B == [x' = x]_x\nBad == []B"),
        ("F54BoxNotAct", "Bad == [](~[x' = x]_x)"),
        ("F54ActionAndTemp", "Bad == (x' = x) /\\ []TRUE"),
        ("F54ActionOrTemp", "Bad == (x' = x) \\/ []TRUE"),
        ("F54ActionImpTemp", "Bad == (x' = x) => []TRUE"),
        ("F54ActionEqvTemp", "Bad == (x' = x) <=> []TRUE"),
        ("F54QuantDomTemp", "Bad == \\A i \\in []TRUE : TRUE"),
        ("F54QuantDomActTempBody", "Bad == \\A i \\in {x'} : []TRUE"),
        ("F54ChooseDomTemp", "Bad == CHOOSE i \\in []TRUE : TRUE"),
        ("F54ChooseBodyTemp", "Bad == CHOOSE i \\in {0} : []TRUE"),
        ("F54LeadsToBoxAct", "Bad == [x' = x]_x ~> TRUE"),
        ("F54LeadsToAngle", "Bad == <<x' = x>>_x ~> TRUE"),
        ("F54GuaranteeAct", "Bad == (x' = x) -+-> TRUE"),
        ("F54CdotTemp", "Bad == ([]TRUE) \\cdot TRUE"),
        ("F54EqTemp", "Bad == ([]TRUE) = TRUE"),
    ];
    for (name_str, body) in f54_bad {
        assert_both_modes(name_str, &tmpl_m(name_str, "", body), CFG_B, &[], 150);
    }
    // Positive controls for F-54
    assert_both_modes("F54ValidTemporalOk", &tmpl_m("F54ValidTemporalOk", "", "Ok1 == [][x' = x]_x\nOk2 == <><<x' = x>>_x\nOk3 == LET T == []TRUE IN x' = x"), CFG_B, &[], 0);
}

#[test]
fn f56_compatible_duplicate_variable_and_constant_declarations() {
    let dup_var_same = "---- MODULE F56DupVar ----\nVARIABLE x\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n";
    assert_both_modes("F56DupVar", dup_var_same, CFG_B, &[], 0);

    let dup_const_same = "---- MODULE F56DupConst ----\nCONSTANT C\nCONSTANT C\nVARIABLE x\nInit == x = C\nNext == UNCHANGED x\n====\n";
    assert_both_modes("F56DupConst", dup_const_same, &format!("CONSTANT C = 0\n{CFG_B}"), &[], 0);

    let x1 = ("/X1.tla", "---- MODULE X1 ----\nVARIABLE x\nIsZ == x = 0\n====\n");
    let x2 = ("/X2.tla", "---- MODULE X2 ----\nVARIABLE x\nStay == x' = x\n====\n");
    let dup_var_ext = "---- MODULE F56ExtVars ----\nEXTENDS X1, X2\nInit == IsZ\nNext == Stay\n====\n";
    assert_both_modes("F56ExtVars", dup_var_ext, CFG_B, &[x1, x2], 0);

    // Incompatible duplicates must still fail with exit 150
    let arity_diff = "---- MODULE F56ArityDiff ----\nCONSTANT C\nCONSTANT C(_)\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n";
    assert_both_modes("F56ArityDiff", arity_diff, CFG_B, &[], 150);

    let kind_diff = "---- MODULE F56KindDiff ----\nVARIABLE x\nCONSTANT x\nInit == x = 0\nNext == UNCHANGED x\n====\n";
    assert_both_modes("F56KindDiff", kind_diff, CFG_B, &[], 150);
}

#[test]
fn all_valid_bundled_library_modules_pass_sany() {
    let bundled: HashMap<String, String> = fasttlc::bundled::BUNDLED
        .iter()
        .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
        .collect();
    // Upstream BagsTheorems / BagsTheorems_proofs fail Java SANY itself (redefine CopiesIn + undefined Range).
    let upstream_invalid = ["BagsTheorems", "BagsTheorems_proofs"];
    for strict in [false, true] {
        let _guard = StrictSanyGuard::enter(strict);
        for &(mod_name, _) in fasttlc::bundled::BUNDLED {
            if upstream_invalid.contains(&mod_name) {
                continue;
            }
            let map = bundled.clone();
            let mut loader = Loader::new(Box::new(move |m| map.get(m).cloned()), build_stdlib());
            loader.globals = global_defs();
            if let Err(e) = loader.load(name(mod_name), None) {
                panic!("bundled module {mod_name} failed SANY (strict={strict}): {:?}", e);
            }
        }
    }
}
