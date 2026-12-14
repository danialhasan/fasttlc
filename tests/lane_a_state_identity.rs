//! Integration and unit regressions for state identity, hash mixing, bounded `FpSet` probing,
//! assumption/axiom checking, zero-state guards, symbolic set semantics, membership type checks,
//! and bit-packing domain-inference bounds.

use fasttlc::checker::{fp_finish128, var_term128, Fp128, FpSet, SegmentFull, SEGMENTS};
use fasttlc::cli::run_cli;
use fasttlc::host::{Host, HostRef};
use fasttlc::value::{
    elem_term, elem_term128, entry_term, entry_term128, int_word, int_word128, set_tag128,
    value_word, value_word128, SetK, SetV, TupleV, Value, Word128,
};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::{Arc, Mutex};
use std::time::Instant;

static ENV_LOCK: Mutex<()> = Mutex::new(());

struct EnvGuard {
    saved: Vec<(&'static str, Option<String>)>,
}

impl EnvGuard {
    fn capture(keys: &[&'static str]) -> Self {
        let saved = keys.iter().map(|&k| (k, std::env::var(k).ok())).collect();
        Self { saved }
    }
}

impl Drop for EnvGuard {
    fn drop(&mut self) {
        for (k, v) in &self.saved {
            match v {
                Some(val) => std::env::set_var(k, val),
                None => std::env::remove_var(k),
            }
        }
    }
}

struct MemHost {
    files: HashMap<String, Vec<u8>>,
    out: RefCell<String>,
    err: RefCell<String>,
}

impl MemHost {
    fn new(name: &str, tla: &str, cfg: &str) -> Rc<Self> {
        let mut files = HashMap::new();
        files.insert(format!("/{name}.tla"), tla.as_bytes().to_vec());
        files.insert(format!("/{name}.cfg"), cfg.as_bytes().to_vec());
        Rc::new(Self { files, out: RefCell::new(String::new()), err: RefCell::new(String::new()) })
    }
}

impl Host for MemHost {
    fn read_file(&self, path: &str) -> Result<Vec<u8>, String> {
        self.files.get(path).cloned().ok_or_else(|| format!("missing {path}"))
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
        Err("exec disabled".into())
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

fn run_json_with_err(name: &str, tla: &str, cfg: &str, extra_args: &[&str]) -> (i32, String, String) {
    let host = MemHost::new(name, tla, cfg);
    let href: HostRef = host.clone();
    let mut argv: Vec<String> = vec!["-json".into()];
    for a in extra_args {
        argv.push((*a).into());
    }
    argv.push("-config".into());
    argv.push(format!("/{name}.cfg"));
    argv.push(format!("/{name}.tla"));
    let rc = run_cli(&argv, href, &[]);
    let out = host.out.borrow().clone();
    let err = host.err.borrow().clone();
    (rc, out, err)
}

fn run_json(name: &str, tla: &str, cfg: &str, extra_args: &[&str]) -> (i32, String) {
    let (rc, out, _) = run_json_with_err(name, tla, cfg, extra_args);
    (rc, out)
}

type ModeSpec = (&'static str, &'static [(&'static str, Option<&'static str>)], &'static [&'static str]);

fn run_five_modes(name: &str, tla: &str, cfg: &str, extra_args: &[&str]) -> Vec<(&'static str, i32, String)> {
    let modes: [ModeSpec; 5] = [
        ("default-w1", &[("EVERYSTATE_BITPACK", None), ("EVERYSTATE_STEP_CACHE", None), ("EVERYSTATE_PAR_MIN", None), ("EVERYSTATE_PAR_CHUNK", None)], &["-workers", "1"]),
        ("no-bitpack", &[("EVERYSTATE_BITPACK", Some("0")), ("EVERYSTATE_STEP_CACHE", None), ("EVERYSTATE_PAR_MIN", None), ("EVERYSTATE_PAR_CHUNK", None)], &["-workers", "1"]),
        ("no-bp-no-stepcache", &[("EVERYSTATE_BITPACK", Some("0")), ("EVERYSTATE_STEP_CACHE", Some("off")), ("EVERYSTATE_PAR_MIN", None), ("EVERYSTATE_PAR_CHUNK", None)], &["-workers", "1"]),
        ("parallel-w4", &[("EVERYSTATE_BITPACK", Some("0")), ("EVERYSTATE_STEP_CACHE", None), ("EVERYSTATE_PAR_MIN", Some("1")), ("EVERYSTATE_PAR_CHUNK", Some("1"))], &["-workers", "4"]),
        ("lncheck-final", &[("EVERYSTATE_BITPACK", None), ("EVERYSTATE_STEP_CACHE", None), ("EVERYSTATE_PAR_MIN", None), ("EVERYSTATE_PAR_CHUNK", None)], &["-workers", "1", "-lncheck", "final"]),
    ];

    let mut out = Vec::with_capacity(modes.len());
    for (label, envs, mode_args) in modes {
        for (k, v) in envs {
            match v {
                Some(val) => std::env::set_var(k, val),
                None => std::env::remove_var(k),
            }
        }
        let mut args: Vec<&str> = mode_args.to_vec();
        args.extend_from_slice(extra_args);
        let (rc, txt) = run_json(name, tla, cfg, &args);
        out.push((label, rc, txt));
    }
    out
}

fn extract_u64_field(json: &str, field: &str) -> Option<u64> {
    let needle = format!("\"{field}\":");
    let start = json.find(&needle)? + needle.len();
    let rest = &json[start..];
    let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
    rest[..end].parse().ok()
}

// ============================================================================
// F-01: Hash mixing, collision resistance, 5-mode matrix, and delta-word parity
// ============================================================================

#[test]
fn f01_known_collision_pairs_and_canonical_words() {
    let s1 = SetV::of(vec![Value::Int(32), Value::Int(222)]);
    let s2 = SetV::of(vec![Value::Int(121), Value::Int(137)]);
    assert_ne!(value_word(&s1).unwrap(), value_word(&s2).unwrap(), "{{32, 222}} and {{121, 137}} must not collide");

    let t1 = Value::Tuple(TupleV::rc(vec![Value::Int(43), Value::Int(270)]));
    let t2 = Value::Tuple(TupleV::rc(vec![Value::Int(211), Value::Int(326)]));
    assert_ne!(value_word(&t1).unwrap(), value_word(&t2).unwrap(), "<<43, 270>> and <<211, 326>> must not collide");

    // Order asymmetry for tuples/functions.
    let a = Value::Tuple(TupleV::rc(vec![Value::Int(1), Value::Int(2)]));
    let b = Value::Tuple(TupleV::rc(vec![Value::Int(2), Value::Int(1)]));
    assert_ne!(value_word(&a).unwrap(), value_word(&b).unwrap());
    assert_ne!(entry_term(int_word(1), int_word(2)), entry_term(int_word(2), int_word(1)));

    // Interval vs enumerated set must hash identically (both 128-bit and 64-bit low half).
    let iv = Value::Set(Rc::new(SetV::new(SetK::Interval(1, 5))));
    let en = SetV::of((1..=5).map(Value::Int).collect());
    assert_eq!(value_word128(&iv).unwrap(), value_word128(&en).unwrap());
    assert_eq!(value_word(&iv).unwrap(), value_word(&en).unwrap());

    // 128-bit additive identity: adding/removing an element matches full set word.
    let w12 = value_word128(&SetV::of(vec![Value::Int(1), Value::Int(2)])).unwrap();
    let w123 = value_word128(&SetV::of(vec![Value::Int(1), Value::Int(2), Value::Int(3)])).unwrap();
    let delta = w12
        .wrapping_sub(set_tag128(2))
        .wrapping_add(set_tag128(3))
        .wrapping_add(elem_term128(int_word128(3)));
    assert_eq!(delta, w123);
    assert_ne!(
        entry_term128(int_word128(1), int_word128(2)),
        entry_term128(int_word128(2), int_word128(1))
    );

    // 4-element additive 64-bit collision pair must be distinct in 128-bit words.
    let c4_a = SetV::of(vec![Value::Int(48303), Value::Int(78738), Value::Int(153413), Value::Int(226702)]);
    let c4_b = SetV::of(vec![Value::Int(279361), Value::Int(387771), Value::Int(453003), Value::Int(514844)]);
    assert_ne!(value_word128(&c4_a).unwrap(), value_word128(&c4_b).unwrap());

    // 8-element zero-slot aliasing pair must be distinct in 128-bit words.
    let c8_a = SetV::of(
        [1058614, 1129370, 1244496, 1269409, 1341890, 1440686, 1445078, 1564813]
            .into_iter()
            .map(Value::Int)
            .collect(),
    );
    let c8_b = SetV::of(
        [2152755, 2217469, 2246655, 2316192, 2388579, 2470696, 2497904, 2564263]
            .into_iter()
            .map(Value::Int)
            .collect(),
    );
    assert_ne!(value_word128(&c8_a).unwrap(), value_word128(&c8_b).unwrap());

    // Full 64-bit integer preservation (top bits must not be truncated).
    assert_ne!(int_word(0), int_word(1i64 << 60));
    assert_ne!(int_word(-1), int_word((1i64 << 60) - 1));
    assert_ne!(int_word128(0), int_word128(1i64 << 60));
}

#[test]
fn f01_collision_resistance_small_ints_sets_and_tuples() {
    // 1. All integers in -10000..=10000 produce distinct int_word and elem_term values.
    let mut seen_i = HashSet::with_capacity(20_001);
    let mut seen_e = HashSet::with_capacity(20_001);
    for i in -10_000..=10_000i64 {
        let iw = int_word(i);
        assert!(seen_i.insert(iw), "int_word collision at {i}");
        assert!(seen_e.insert(elem_term(iw)), "elem_term collision at {i}");
    }

    // 2. All 2-element sets {a, b} with 0 <= a < b < 600 (179,700 distinct sets).
    let terms: Vec<Word128> = (0..600i64).map(|i| elem_term128(int_word128(i))).collect();
    let tag2 = set_tag128(2);
    let mut set2 = HashSet::with_capacity(180_000);
    for a in 0..600 {
        for b in (a + 1)..600 {
            let w = tag2.wrapping_add(terms[a]).wrapping_add(terms[b]);
            assert!(set2.insert(w), "2-set hash collision at {{{a}, {b}}}");
        }
    }

    // 3. All 2-tuples <<a, b>> with 0 <= a, b < 400 (160,000 distinct tuples).
    let k1 = int_word128(1);
    let k2 = int_word128(2);
    let t1: Vec<Word128> = (0..400i64).map(|i| entry_term128(k1, int_word128(i))).collect();
    let t2: Vec<Word128> = (0..400i64).map(|i| entry_term128(k2, int_word128(i))).collect();
    let mut tup2 = HashSet::with_capacity(160_000);
    for (a, &wa) in t1.iter().enumerate() {
        for (b, &wb) in t2.iter().enumerate() {
            let w = wa.wrapping_add(wb);
            assert!(tup2.insert(w), "2-tuple hash collision at <<{a}, {b}>>");
        }
    }
}

#[test]
fn f01_safety_repros_fail_with_exit_12_across_all_five_modes() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&[
        "EVERYSTATE_BITPACK",
        "EVERYSTATE_STEP_CACHE",
        "EVERYSTATE_PAR_MIN",
        "EVERYSTATE_PAR_CHUNK",
        "EVERYSTATE_VERIFY_DELTAS",
    ]);
    std::env::remove_var("EVERYSTATE_VERIFY_DELTAS");

    let tla = r#"---- MODULE CollisionSafety ----
EXTENDS TLC
CONSTANTS A, B
VARIABLE owner
Pool == {A, B}
Init == (\E p \in Pool : owner = p) \/ (owner = A)
Next == owner' \in Pool
Inv == owner \in Pool
====
"#;

    let set_cfg = "CONSTANTS\n  A = {121, 137}\n  B = {32, 222}\n  Pool = {{32, 222}}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (mode, rc, out) in run_five_modes("CollisionSafety", tla, set_cfg, &[]) {
        assert_eq!(rc, 12, "F-01 set repro mode {mode} must exit 12, got {rc}: {out}");
        assert!(out.contains("\"status\":\"invariant-init\""), "mode {mode}: {out}");
    }

    let tup_tla = r#"---- MODULE CollisionSafetyTup ----
VARIABLE owner
A == <<211, 326>>
B == <<43, 270>>
Pool == {B}
Init == (\E p \in Pool : owner = p) \/ (owner = A)
Next == owner' \in Pool
Inv == owner \in Pool
====
"#;
    let tup_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (mode, rc, out) in run_five_modes("CollisionSafetyTup", tup_tla, tup_cfg, &[]) {
        assert_eq!(rc, 12, "F-01 tuple repro mode {mode} must exit 12, got {rc}: {out}");
        assert!(out.contains("\"status\":\"invariant-init\""), "mode {mode}: {out}");
    }
}

#[test]
fn f01_five_mode_identical_counts_and_stepcache_delta_verification() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&[
        "EVERYSTATE_BITPACK",
        "EVERYSTATE_STEP_CACHE",
        "EVERYSTATE_PAR_MIN",
        "EVERYSTATE_PAR_CHUNK",
        "EVERYSTATE_VERIFY_DELTAS",
    ]);

    // Exercises sets, bags, and function EXCEPT updates so stepcache::delta_word runs on all 3 DOp kinds.
    let tla = r#"---- MODULE DeltaParity ----
EXTENDS Naturals, Bags
VARIABLES s, b, f
Init == s = {} /\ b = EmptyBag /\ f = [i \in 1..2 |-> 0]
AddSet == \E x \in {32, 121, 137, 222} : s' = s \cup {x} /\ UNCHANGED <<b, f>>
RemSet == \E x \in s : s' = s \ {x} /\ UNCHANGED <<b, f>>
AddBag == \E x \in {1, 2} : BagCardinality(b) < 2 /\ b' = b (+) SetToBag({x}) /\ UNCHANGED <<s, f>>
RemBag == \E x \in DOMAIN b : b' = b (-) SetToBag({x}) /\ UNCHANGED <<s, f>>
UpdFcn == \E k \in 1..2 : f[k] < 1 /\ f' = [f EXCEPT ![k] = @ + 1] /\ UNCHANGED <<s, b>>
Next == AddSet \/ RemSet \/ AddBag \/ RemBag \/ UpdFcn
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    // First verify stepcache delta_word against full value_word on every single cached step.
    std::env::set_var("EVERYSTATE_BITPACK", "0");
    std::env::set_var("EVERYSTATE_STEP_CACHE", "always");
    std::env::set_var("EVERYSTATE_VERIFY_DELTAS", "1");
    let (rc_v, out_v) = run_json("DeltaParity", tla, cfg, &["-workers", "1"]);
    assert_eq!(rc_v, 0, "delta verification failed: {out_v}");
    let expected_distinct = extract_u64_field(&out_v, "distinct").unwrap();
    let expected_generated = extract_u64_field(&out_v, "generated").unwrap();
    assert_eq!(expected_distinct, 16 * 6 * 4, "expected 2^4 * 6 * 4 = 384 distinct states");
    std::env::remove_var("EVERYSTATE_VERIFY_DELTAS");

    for (mode, rc, out) in run_five_modes("DeltaParity", tla, cfg, &[]) {
        assert_eq!(rc, 0, "mode {mode} failed: {out}");
        assert_eq!(extract_u64_field(&out, "distinct"), Some(expected_distinct), "distinct mismatch in {mode}: {out}");
        assert_eq!(extract_u64_field(&out, "generated"), Some(expected_generated), "generated mismatch in {mode}: {out}");
    }
}

// ============================================================================
// F-02: Temporal / liveness regressions (WF, SF, []<>, <>[], ~>, stuttering)
// ============================================================================

#[test]
fn f02_liveness_regressions_wf_sf_leads_to_and_stuttering() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&[
        "EVERYSTATE_BITPACK",
        "EVERYSTATE_STEP_CACHE",
        "EVERYSTATE_PAR_MIN",
        "EVERYSTATE_PAR_CHUNK",
    ]);

    // 1. Exact F-02 repro: WF forces transition {32,222} -> {121,137}, violating []<>(x = {32,222}).
    let tla_wf = r#"---- MODULE LiveWF ----
VARIABLE x
Init == x = {32, 222}
Next == x' = {121, 137}
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == []<>(x = {32, 222})
====
"#;
    let cfg = "SPECIFICATION Spec\nPROPERTY P\n";
    for (mode, rc, out) in run_five_modes("LiveWF", tla_wf, cfg, &[]) {
        assert_eq!(rc, 13, "F-02 WF repro mode {mode} must exit 13: {out}");
        assert!(out.contains("\"status\":\"liveness\""), "mode {mode}: {out}");
    }

    // 2. Strong fairness SF with tuple pair <<43,270>> -> <<211,326>> violating <>[](x = <<43,270>>).
    let tla_sf = r#"---- MODULE LiveSF ----
VARIABLE x
Init == x = <<43, 270>>
Next == x = <<43, 270>> /\ x' = <<211, 326>>
Spec == Init /\ [][Next]_x /\ SF_x(Next)
P == <>[](x = <<43, 270>>)
====
"#;
    for (mode, rc, out) in run_five_modes("LiveSF", tla_sf, "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n", &[]) {
        assert_eq!(rc, 13, "F-02 SF repro mode {mode} must exit 13: {out}");
        assert!(out.contains("\"status\":\"liveness\""), "mode {mode}: {out}");
    }

    // 3. Leads-to (~>): under WF, {32,222} ~> {121,137} holds (exit 0), while without WF stuttering violates it (exit 13).
    let tla_lt_ok = r#"---- MODULE LiveLeadsToOk ----
VARIABLE x
Init == x = {32, 222}
Next == x = {32, 222} /\ x' = {121, 137}
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == (x = {32, 222}) ~> (x = {121, 137})
====
"#;
    for (mode, rc, out) in run_five_modes("LiveLeadsToOk", tla_lt_ok, "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n", &[]) {
        assert_eq!(rc, 0, "F-02 valid ~> mode {mode} must exit 0: {out}");
    }

    let tla_lt_stutter = r#"---- MODULE LiveLeadsToStutter ----
VARIABLE x
Init == x = {32, 222}
Next == x = {32, 222} /\ x' = {121, 137}
Spec == Init /\ [][Next]_x
P == (x = {32, 222}) ~> (x = {121, 137})
====
"#;
    for (mode, rc, out) in run_five_modes("LiveLeadsToStutter", tla_lt_stutter, "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n", &[]) {
        assert_eq!(rc, 13, "F-02 stuttering ~> mode {mode} must exit 13: {out}");
    }
}

// ============================================================================
// F-04: Bounded FpSet probing and single-segment saturation
// ============================================================================

#[test]
fn f04_fpset_2048_colliding_segment_keys_terminate_and_preserve_membership() {
    // All keys share top 6 bits of `lo` == 0 (segment 0).
    let keys: Vec<Fp128> = (1..=2048u64).map(|i| Fp128::new((i << 1) | 1, i.wrapping_mul(0x9E37_79B9_7F4A_7C15))).collect();
    assert!(keys.iter().all(|&k| FpSet::segment(k) == 0));

    // 1. Growing segmented table (`FpSet::new()` starts at 65,536 = 64 x 1,024).
    let mut set = FpSet::new();
    for (idx, &k) in keys.iter().enumerate() {
        let id = (idx as u32) + 1;
        assert_eq!(set.put(k, id), None, "first insert of key {idx} must be unseen");
        assert_eq!(set.put(k, id + 10_000), Some(id), "duplicate insert must return original id");
    }
    assert_eq!(set.len(), 2048);
    for (idx, &k) in keys.iter().enumerate() {
        let id = (idx as u32) + 1;
        assert_eq!(set.get(k), Some(id));
        assert!(set.contains(k));
        assert!(set.has(k));
    }
    // Absent keys in the same segment must return None / false without looping.
    for j in 2049..=2100u64 {
        let absent = Fp128::new((j << 1) | 1, j);
        assert_eq!(FpSet::segment(absent), 0);
        assert_eq!(set.get(absent), None);
        assert!(!set.contains(absent));
        assert!(!set.has(absent));
    }

    // 2. Unsegmented -> segmented transition when > 1024 keys land in segment 0!
    let mut small = FpSet::with_capacity(16);
    for (idx, &k) in keys.iter().enumerate() {
        assert_eq!(small.put(k, (idx as u32) + 1), None);
    }
    // Force growth across the 32,768 -> 65,536+ segmented threshold with keys in other segments.
    for j in 1..=16_000u64 {
        let other = Fp128::new((1u64 << 58) | (j << 1) | 1, j);
        assert_eq!(small.put(other, 99_999), None);
    }
    assert!(small.segmented());
    for (idx, &k) in keys.iter().enumerate() {
        assert_eq!(small.get(k), Some((idx as u32) + 1));
    }

    // 3. Fixed table saturation via insert_owned / put_shared / put_owned returns SegmentFull.
    let mut fixed = FpSet::with_capacity(1 << 16); // 64 segments of 1,024 slots
    for &k in &keys[..1024] {
        assert_eq!(fixed.insert_owned(k), Ok(true));
    }
    fixed.add_len(1024);
    // Duplicates still return Ok(false).
    assert_eq!(fixed.insert_owned(keys[0]), Ok(false));
    assert_eq!(fixed.insert_owned(keys[1023]), Ok(false));
    // 1,025th distinct key in full segment 0 MUST return Err(SegmentFull) immediately!
    assert_eq!(fixed.insert_owned(keys[1024]), Err(SegmentFull));
    assert_eq!(fixed.put_shared(keys[1024], 1), Err(SegmentFull));
    assert_eq!(fixed.put_owned(keys[1024], 1), Err(SegmentFull));
    assert!(!fixed.room(1), "room(1) must be false when segment 0 is full");
    let mut seg_more = [0usize; SEGMENTS];
    seg_more[1] = 1;
    assert!(!fixed.room_segments(1, &seg_more), "room_segments must reject when segment 0 >= 75%");
    // Lookups for an absent key in the 100%-full segment must terminate and return None/false!
    assert_eq!(fixed.get(keys[1024]), None);
    assert!(!fixed.has(keys[1024]));
    assert!(!fixed.contains(keys[1024]));
    // Subsequent put() on &mut FpSet recovers cleanly by growing and inserting the 1,025th key.
    assert_eq!(fixed.put(keys[1024], 4242), None);
    assert_eq!(fixed.get(keys[1024]), Some(4242));
}

#[test]
fn f04_model_check_1025_single_segment_states_seq_and_parallel() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&[
        "EVERYSTATE_BITPACK",
        "EVERYSTATE_STEP_CACHE",
        "EVERYSTATE_PAR_MIN",
        "EVERYSTATE_PAR_CHUNK",
    ]);

    // Compute 1,030 integers whose single-variable 128-bit state fingerprint lands in segment 0.
    let state_fp = |i: i64| -> Fp128 { fp_finish128(var_term128(0, int_word128(i))) };
    let mut vals: Vec<i64> = Vec::with_capacity(1030);
    let mut cand = 0i64;
    while vals.len() < 1030 {
        if FpSet::segment(state_fp(cand)) == 0 {
            vals.push(cand);
        }
        cand += 1;
    }
    let list = vals.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(", ");

    let tla = r#"---- MODULE SegSaturation ----
EXTENDS Integers
CONSTANT D
VARIABLE x
Init == x = -1
Next == (x = -1 /\ x' \in D) \/ (x # -1 /\ UNCHANGED x)
====
"#;
    let cfg = format!("CONSTANT D = {{{list}}}\nINIT Init\nNEXT Next\n");

    // Sequential (no bitpack)
    std::env::set_var("EVERYSTATE_BITPACK", "0");
    std::env::remove_var("EVERYSTATE_PAR_MIN");
    let (rc_seq, out_seq) = run_json("SegSaturation", tla, &cfg, &["-workers", "1"]);
    assert_eq!(rc_seq, 0, "F-04 sequential failed: {out_seq}");
    assert_eq!(extract_u64_field(&out_seq, "distinct"), Some(1031));

    // Parallel (forces parallel level expansion + Claim/early-merge on all 1,030 segment-0 keys)
    std::env::set_var("EVERYSTATE_PAR_MIN", "1");
    std::env::set_var("EVERYSTATE_PAR_CHUNK", "16");
    let (rc_par, out_par) = run_json("SegSaturation", tla, &cfg, &["-workers", "4"]);
    assert_eq!(rc_par, 0, "F-04 parallel failed: {out_par}");
    assert_eq!(extract_u64_field(&out_par, "distinct"), Some(1031));
}

// ============================================================================
// F-06: EVERYSTATE_DEBUG_ASSUMES must never swallow assumption failures
// ============================================================================

#[test]
fn f06_debug_assumes_never_swallows_failures() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&["EVERYSTATE_DEBUG_ASSUMES", "EVERYSTATE_BITPACK"]);
    std::env::remove_var("EVERYSTATE_BITPACK");

    let tla = r#"---- MODULE BadAssume ----
VARIABLE x
ASSUME 1 = 1
ASSUME FALSE
Init == x = 0
Next == UNCHANGED x
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";

    for val in [None, Some(""), Some("0"), Some("false"), Some("1"), Some("true"), Some("2")] {
        match val {
            Some(v) => std::env::set_var("EVERYSTATE_DEBUG_ASSUMES", v),
            None => std::env::remove_var("EVERYSTATE_DEBUG_ASSUMES"),
        }
        let (rc, out) = run_json("BadAssume", tla, cfg, &["-workers", "1"]);
        assert_eq!(rc, 10, "EVERYSTATE_DEBUG_ASSUMES={val:?} must exit 10, got {rc}: {out}");
        assert!(out.contains("\"status\":\"assumption\""), "val={val:?}: {out}");
    }
}

// ============================================================================
// Zero-state guard (supports F-07 / F-08 / F-11)
// ============================================================================

#[test]
fn zero_state_guard_rejects_missing_behavior_when_variables_exist() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&["EVERYSTATE_BITPACK"]);
    std::env::remove_var("EVERYSTATE_BITPACK");

    let tla = r#"---- MODULE MissingBehavior ----
EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n < 5 /\ n' = n + 1
NeverFour == n # 4
====
"#;
    for (label, cfg) in [("empty-cfg", ""), ("inv-only-cfg", "INVARIANT NeverFour\n")] {
        let (rc, out) = run_json("MissingBehavior", tla, cfg, &["-workers", "1"]);
        assert_ne!(rc, 0, "{label}: variables declared with no INIT/SPEC must not exit 0: {out}");
        assert!(!out.contains("\"status\":\"ok\""), "{label}: must not report status ok: {out}");
    }

    // Assumption-only spec with NO variables still passes with exit 0 (TLC parity).
    let no_vars = "---- MODULE AssumeOnly ----\nASSUME 1 = 1\n====\n";
    let (rc_nv, out_nv) = run_json("AssumeOnly", no_vars, "", &["-workers", "1"]);
    assert_eq!(rc_nv, 0, "variable-free assumption-only spec must exit 0: {out_nv}");

    // Spec with variables and explicit Init evaluating to empty still matches Java TLC (exit 0).
    let empty_init = "---- MODULE EmptyInit ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in 10..(-5)\nNext == UNCHANGED x\n====\n";
    let (rc_ei, out_ei) = run_json("EmptyInit", empty_init, "INIT Init\nNEXT Next\n", &["-workers", "1"]);
    assert_eq!(rc_ei, 0, "explicit empty Init must match Java TLC exit 0: {out_ei}");
}

// ============================================================================
// F-52: Non-constant ASSUME / AXIOM rejected; constant AXIOM skipped (TLC parity)
// ============================================================================

#[test]
fn f52_nonconstant_assumes_and_axioms_rejected_and_constant_axiom_parity() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&["EVERYSTATE_DEBUG_ASSUMES", "EVERYSTATE_BITPACK"]);
    std::env::remove_var("EVERYSTATE_DEBUG_ASSUMES");
    std::env::remove_var("EVERYSTATE_BITPACK");

    let nonconst_cases = [
        ("AssumeStateShortCircuit", "ASSUME TRUE \\/ x = 0"),
        ("AssumeActionShortCircuit", "ASSUME TRUE \\/ x' = 0"),
        ("AssumeTemporalShortCircuit", "ASSUME TRUE \\/ []TRUE"),
        ("AxiomStateShortCircuit", "AXIOM TRUE \\/ x = 0"),
    ];
    for (name, stmt) in nonconst_cases {
        let tla = format!("---- MODULE {name} ----\nVARIABLE x\n{stmt}\nInit == x = 0\nNext == UNCHANGED x\n====\n");
        let (rc, out) = run_json(name, &tla, "INIT Init\nNEXT Next\n", &["-workers", "1"]);
        assert_ne!(rc, 0, "F-52 {name} ({stmt}) must fail, got rc=0: {out}");
    }

    // Constant-level AXIOM is skipped at runtime (matching Java TLC SpecProcessor.assumptionIsAxiom).
    let const_axiom = r#"---- MODULE ConstAxiom ----
EXTENDS Naturals
VARIABLE x
AXIOM Induction == \A f : f[0] => \A n \in Nat : f[n]
AXIOM FALSE
Init == x = 0
Next == UNCHANGED x
====
"#;
    let (rc_ax, out_ax) = run_json("ConstAxiom", const_axiom, "INIT Init\nNEXT Next\n", &["-workers", "1"]);
    assert_eq!(rc_ax, 0, "constant-level AXIOM must match Java TLC (exit 0): {out_ax}");

    // Constant-level ASSUMPTION FALSE still fails with exit 10.
    let bad_assm = "---- MODULE BadAssumption ----\nVARIABLE x\nASSUMPTION FALSE\nInit == x = 0\nNext == UNCHANGED x\n====\n";
    let (rc_as, out_as) = run_json("BadAssumption", bad_assm, "INIT Init\nNEXT Next\n", &["-workers", "1"]);
    assert_eq!(rc_as, 10, "ASSUMPTION FALSE must fail with exit 10: {out_as}");
}

// ============================================================================
// F-40 & F-41: Symbolic set finiteness, cardinality, and equality
// ============================================================================

#[test]
fn f40_f41_symbolic_set_finiteness_cardinality_and_equality() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&["EVERYSTATE_BITPACK"]);

    let tla = r#"---- MODULE SymSetSemantics ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv ==
  /\ x = 0
  \* F-40: finiteness
  /\ IsFiniteSet([{} -> Nat])
  /\ IsFiniteSet([Nat -> {}])
  /\ IsFiniteSet([Nat -> {1}])
  /\ IsFiniteSet({} \X Nat)
  /\ IsFiniteSet([a : {}, b : Nat])
  /\ IsFiniteSet(Seq({}))
  /\ ~IsFiniteSet(Seq({1}))
  /\ IsFiniteSet({y \in Nat : FALSE})
  /\ ~IsFiniteSet(Nat)
  \* F-40: cardinality
  /\ Cardinality([{} -> Nat]) = 1
  /\ Cardinality([Nat -> {}]) = 0
  /\ Cardinality([Nat -> {1}]) = 1
  /\ Cardinality({} \X Nat) = 0
  /\ Cardinality([a : {}, b : Nat]) = 0
  /\ Cardinality(Seq({})) = 1
  /\ Cardinality({y \in Nat : FALSE}) = 0
  \* F-41: symbolic set equality
  /\ {y \in Nat : FALSE} = {}
  /\ [{} -> Nat] = {<<>>}
  /\ [Nat -> {}] = {}
  /\ ({} \X Nat) = {}
  /\ [a : {}, b : Nat] = {}
  /\ Seq({}) = {<<>>}
  /\ [{} -> Nat] = Seq({})
  /\ Seq({0}) = Seq({0})
  /\ Seq({0}) # Seq({1})
  /\ [Nat -> Nat] = [Nat -> Nat]
  /\ ({0} \X Nat) = ({0} \X Nat)
  /\ Nat # {}
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for bp in [None, Some("0")] {
        match bp {
            Some(v) => std::env::set_var("EVERYSTATE_BITPACK", v),
            None => std::env::remove_var("EVERYSTATE_BITPACK"),
        }
        let (rc, out) = run_json("SymSetSemantics", tla, cfg, &["-workers", "1"]);
        assert_eq!(rc, 0, "F-40/F-41 (bp={bp:?}) failed: {out}");
    }

    // Undecidable non-enumerable filter equality must NOT silently return FALSE; it must error!
    let undecidable = r#"---- MODULE UndecidableFilterEq ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == {y \in Nat : y < 0} # {}
====
"#;
    std::env::remove_var("EVERYSTATE_BITPACK");
    let (rc_u, out_u) = run_json("UndecidableFilterEq", undecidable, cfg, &["-workers", "1"]);
    assert_ne!(rc_u, 0, "non-trivially-empty infinite filter equality must error, got rc=0: {out_u}");
}

// ============================================================================
// F-42: Membership type errors in Seq, RecSet, and Cross
// ============================================================================

#[test]
fn f42_membership_type_errors_and_valid_edge_cases() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&["EVERYSTATE_BITPACK"]);

    let error_cases = [
        ("IntInSeq", "EXTENDS Sequences", "0 \\in Seq({0})", ""),
        ("IntNotInSeq", "EXTENDS Sequences", "0 \\notin Seq({0})", ""),
        ("IntNotInRecSet", "EXTENDS Sequences", "0 \\notin [a : {0}]", ""),
        ("IntNotInCross", "EXTENDS Sequences", "0 \\notin ({0} \\X {0})", ""),
        ("RecNotInSeq", "EXTENDS Sequences", "[a |-> 0] \\notin Seq({0})", ""),
        ("TupNotInRecSet", "EXTENDS Sequences", "<<0>> \\notin [a : {0}]", ""),
        ("RecNotInCross", "EXTENDS Sequences", "[a |-> 0] \\notin ({0} \\X {0})", ""),
        ("IntNotInEmptyCross", "EXTENDS Sequences", "0 \\notin ({} \\X {0})", ""),
        ("IntNotInEmptyRecSet", "EXTENDS Sequences", "0 \\notin [a : {}]", ""),
        ("IntNotInEmptySeq", "EXTENDS Sequences", "0 \\notin Seq({})", ""),
        ("TypedMvNotInSeq", "EXTENDS Sequences\nCONSTANT T_1", "T_1 \\notin Seq({0})", "CONSTANT T_1 = T_1\n"),
        ("TypedMvNotInRec", "EXTENDS Sequences\nCONSTANT T_1", "T_1 \\notin [a : {0}]", "CONSTANT T_1 = T_1\n"),
        ("TypedMvNotInCross", "EXTENDS Sequences\nCONSTANT T_1", "T_1 \\notin ({0} \\X {0})", "CONSTANT T_1 = T_1\n"),
    ];
    for (name, hdr, expr, extra_cfg) in error_cases {
        let tla = format!("---- MODULE {name} ----\n{hdr}\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x = 0 /\\ ({expr})\n====\n");
        let cfg = format!("{extra_cfg}INIT Init\nNEXT Next\nINVARIANT Inv\n");
        for bp in [None, Some("0")] {
            match bp {
                Some(v) => std::env::set_var("EVERYSTATE_BITPACK", v),
                None => std::env::remove_var("EVERYSTATE_BITPACK"),
            }
            let (rc, out) = run_json(name, &tla, &cfg, &["-workers", "1"]);
            assert!(rc != 0 && rc != 12, "F-42 {name} (bp={bp:?}) must raise eval error, got rc={rc}: {out}");
        }
    }

    // Valid TLA+ membership and non-membership edge cases must still succeed (exit 0).
    let valid_tla = r#"---- MODULE ValidMembership ----
EXTENDS Sequences, TLC
CONSTANT mv
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv ==
  /\ x = 0
  /\ <<>> \in Seq({})
  /\ <<>> \in Seq({0})
  /\ <<0>> \in Seq({0})
  /\ <<1>> \notin Seq({0})
  /\ [i \in {} |-> 0] \in Seq({0})
  /\ <<>> \notin [a : {0}]
  /\ [b |-> 0] \notin [a : {0}]
  /\ [b |-> "str"] \notin [a : {0}]
  /\ [a |-> 0, b |-> 1] \notin [a : {0}]
  /\ [a |-> 0] \in [a : {0}]
  /\ <<>> \notin ({0} \X {0})
  /\ <<0>> \notin ({0} \X {0})
  /\ <<0, 0>> \in ({0} \X {0})
  /\ (0 :> 1) \notin ({0, 1} \X {0, 1})
  /\ [i \in {2, 3} |-> 0] \notin ({0} \X {0})
  /\ mv \notin Seq({0})
  /\ mv \notin [a : {0}]
  /\ mv \notin ({0} \X {0})
====
"#;
    let valid_cfg = "CONSTANT mv = mv\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    for bp in [None, Some("0")] {
        match bp {
            Some(v) => std::env::set_var("EVERYSTATE_BITPACK", v),
            None => std::env::remove_var("EVERYSTATE_BITPACK"),
        }
        let (rc, out) = run_json("ValidMembership", valid_tla, valid_cfg, &["-workers", "1"]);
        assert_eq!(rc, 0, "F-42 valid cases (bp={bp:?}) must pass: {out}");
    }
}

// ============================================================================
// F-05: Bitpack must not materialize huge intervals / advisory TypeOK domains
// ============================================================================

#[test]
fn f05_bitpack_does_not_materialize_huge_intervals_or_advisory_typeok() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&["EVERYSTATE_BITPACK"]);
    std::env::remove_var("EVERYSTATE_BITPACK");

    let cases = [
        (
            "HugeSubsetHint",
            "---- MODULE HugeSubsetHint ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = {}\nNext == UNCHANGED x\nTypeOK == x \\subseteq 1..2147483647\n====\n",
            "INIT Init\nNEXT Next\n",
        ),
        (
            "HugeFcnDomHint",
            "---- MODULE HugeFcnDomHint ----\nEXTENDS Naturals\nVARIABLE f\nInit == f = <<>>\nNext == UNCHANGED f\nTypeOK == f \\in [1..2147483647 -> {0, 1}]\n====\n",
            "INIT Init\nNEXT Next\n",
        ),
        (
            "HugeFilterHint",
            "---- MODULE HugeFilterHint ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nTypeOK == x \\in {i \\in 1..5000000 : i > 0}\n====\n",
            "INIT Init\nNEXT Next\n",
        ),
        (
            "HugeDiffHint",
            "---- MODULE HugeDiffHint ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = {}\nNext == UNCHANGED x\nTypeOK == x \\subseteq (1..5000000) \\ {0}\n====\n",
            "INIT Init\nNEXT Next\n",
        ),
        (
            "HugeConfiguredSubset",
            "---- MODULE HugeConfiguredSubset ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = {}\nNext == UNCHANGED x\nTypeOK == x \\subseteq 1..2147483647\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
        ),
    ];

    for (name, tla, cfg) in cases {
        let t0 = Instant::now();
        let (rc, out) = run_json(name, tla, cfg, &["-workers", "1"]);
        let elapsed = t0.elapsed();
        assert_eq!(rc, 0, "F-05 {name} failed: {out}");
        assert_eq!(extract_u64_field(&out, "distinct"), Some(1), "F-05 {name}: {out}");
        assert!(
            elapsed.as_secs_f64() < 2.0,
            "F-05 {name} took {:?} (likely materialized huge interval!)",
            elapsed
        );
    }
}

// ============================================================================
// Polish Lane 1: 128-bit state identity (R-01), zero-slot FpSet (R-02),
// bitpack elems() guards (R-05 / F-05), parallel JSON Print (N-1),
// Interval/Inf membership (F-42), IsFiniteSet (R-14), kSubset eq (R-15),
// and compositional ASSUME level check (R-20).
// ============================================================================

#[test]
fn r01_r02_constructed_4elem_and_8elem_collisions_fail_across_all_five_modes() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&[
        "EVERYSTATE_BITPACK",
        "EVERYSTATE_STEP_CACHE",
        "EVERYSTATE_PAR_MIN",
        "EVERYSTATE_PAR_CHUNK",
        "EVERYSTATE_VERIFY_DELTAS",
    ]);
    std::env::remove_var("EVERYSTATE_VERIFY_DELTAS");

    let tla = r#"---- MODULE InitialOrbitCollision ----
EXTENDS TLC
CONSTANTS A, B
VARIABLE owner
Pool == {A, B}
Init == (\E p \in Pool : owner = p) \/ (owner = A)
Next == owner' \in Pool
Perms == Permutations(Pool)
Snapshot == <<owner>>
Inv == owner \in Pool
====
"#;

    // R-01: 4-element 64-bit additive collision pair.
    let cfg_r01 = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS\n  Pool = {{48303,78738,153413,226702}}\n  A = {279361,387771,453003,514844}\n  B = 1\n";
    for (mode, rc, out) in run_five_modes("InitialOrbitCollision", tla, cfg_r01, &[]) {
        assert_eq!(rc, 12, "R-01 4-elem repro mode {mode} must exit 12, got {rc}: {out}");
        assert_eq!(extract_u64_field(&out, "distinct"), Some(2), "R-01 mode {mode}: {out}");
        assert!(out.contains("\"status\":\"invariant-init\""), "R-01 mode {mode}: {out}");
    }

    // R-02: 8-element empty-slot aliasing pair.
    let cfg_r02 = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS\n  Pool = {{1058614,1129370,1244496,1269409,1341890,1440686,1445078,1564813}}\n  A = {2152755,2217469,2246655,2316192,2388579,2470696,2497904,2564263}\n  B = 1\n";
    for (mode, rc, out) in run_five_modes("InitialOrbitCollision", tla, cfg_r02, &[]) {
        assert_eq!(rc, 12, "R-02 8-elem repro mode {mode} must exit 12, got {rc}: {out}");
        assert_eq!(extract_u64_field(&out, "distinct"), Some(2), "R-02 mode {mode}: {out}");
        assert!(out.contains("\"status\":\"invariant-init\""), "R-02 mode {mode}: {out}");
    }
}

#[test]
fn r02_fpset_zero_and_sentinel_keys_never_alias_seq_and_parallel() {
    const GOLDEN: u64 = 0x9E37_79B9_7F4A_7C15;
    let special = [
        Fp128::new(0, 0),
        Fp128::new(0, 1),
        Fp128::new(0, GOLDEN),
        Fp128::new(0, u64::MAX),
        Fp128::new(1, 0),
        Fp128::new(1, 1),
        Fp128::new(1, GOLDEN),
        Fp128::new(GOLDEN, 0),
        Fp128::new(GOLDEN, 1),
        Fp128::new(GOLDEN, GOLDEN),
        Fp128::new(u64::MAX, 0),
        Fp128::new(u64::MAX, u64::MAX),
    ];

    // 1. Sequential `put` / `get` / `contains` / `has` across growth (unsegmented -> segmented).
    let mut set = FpSet::with_capacity(16);
    for (idx, &k) in special.iter().enumerate() {
        let id = (idx as u32) + 100;
        assert_eq!(set.get(k), None, "key {idx} ({k:?}) must initially be absent");
        assert!(!set.contains(k));
        assert!(!set.has(k));
        assert_eq!(set.put(k, id), None, "first insert of {k:?} must succeed as unseen");
        assert_eq!(set.put(k, id + 5000), Some(id), "duplicate insert of {k:?} must return original id");
    }
    assert_eq!(set.len(), special.len());
    // Force growth well past segmented threshold.
    for j in 2..=40_000u64 {
        let k = Fp128::new(j.wrapping_mul(GOLDEN) | 1, j);
        assert_eq!(set.put(k, j as u32), None);
    }
    assert!(set.segmented());
    for (idx, &k) in special.iter().enumerate() {
        let id = (idx as u32) + 100;
        assert_eq!(set.get(k), Some(id), "key {k:?} must survive segmented grow without aliasing");
        assert!(set.contains(k));
        assert!(set.has(k));
    }

    // 2. Shared / owned parallel APIs (`put_shared`, `put_owned`, `insert_owned`) + concurrent readers.
    let shared = Arc::new(FpSet::with_capacity(1 << 16));
    let reader_set = shared.clone();
    let reader = std::thread::spawn(move || {
        for _ in 0..2000 {
            for (idx, &k) in special.iter().enumerate() {
                if let Some(got) = reader_set.get(k) {
                    assert_eq!(got, (idx as u32) + 10, "torn or aliased read for {k:?}");
                }
            }
        }
    });
    for (idx, &k) in special.iter().enumerate() {
        let id = (idx as u32) + 10;
        assert_eq!(shared.put_shared(k, id), Ok(None), "put_shared({k:?}) must be unseen");
        assert_eq!(shared.put_shared(k, id + 999), Ok(Some(id)), "put_shared dup must match");
    }
    reader.join().unwrap();
    assert_eq!(shared.len(), special.len());
    for (idx, &k) in special.iter().enumerate() {
        assert_eq!(shared.get(k), Some((idx as u32) + 10));
        assert!(shared.has(k));
    }

    // 3. `insert_owned` path (used by parallel Claim).
    let owned = FpSet::with_capacity(1 << 16);
    for &k in &special {
        assert_eq!(owned.insert_owned(k), Ok(true), "insert_owned({k:?}) must insert once");
        assert_eq!(owned.insert_owned(k), Ok(false), "insert_owned({k:?}) duplicate must return false");
    }
    owned.add_len(special.len());
    assert_eq!(owned.len(), special.len());
    for &k in &special {
        assert!(owned.has(k));
    }
}

#[test]
fn r05_bitpack_guarded_elems_prevent_oom_on_huge_eq_and_fcnset() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&["EVERYSTATE_BITPACK"]);

    // R-05: Subset equality against a 1-billion-element interval (both short-circuited and direct).
    let eq_short = r#"---- MODULE HugeIntervalEq ----
EXTENDS Naturals
VARIABLE x
Init == x = {}
Next == UNCHANGED x
TypeOK == x \in SUBSET {1, 2}
Inv == (x = {}) \/ (x = 1..1000000000)
====
"#;
    let eq_direct = r#"---- MODULE HugeIntervalEqFirst ----
EXTENDS Naturals
VARIABLE x
Init == x = {}
Next == UNCHANGED x
TypeOK == x \in SUBSET {1, 2}
Inv == (x = 1..1000000000) \/ (x = {})
====
"#;
    // Opus F-05: FcnSet membership with a 2-billion-element domain interval.
    let fcn_neg = r#"---- MODULE HugeFcnSetNeg ----
EXTENDS Naturals
VARIABLE f
Init == f = [i \in 1..2 |-> 0]
Next == UNCHANGED f
TypeOK == f \in [1..2 -> 0..1]
Inv == ~(f \in [1..2000000000 -> 0..1])
====
"#;
    let fcn_pos = r#"---- MODULE HugeFcnSetPos ----
EXTENDS Naturals
VARIABLE f
Init == f = [i \in 1..2 |-> 0]
Next == UNCHANGED f
TypeOK == f \in [1..2 -> 0..1]
Inv == f \in [1..2000000000 -> 0..1]
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    for (name, tla, expect_rc) in [
        ("HugeIntervalEq", eq_short, 0),
        ("HugeIntervalEqFirst", eq_direct, 0),
        ("HugeFcnSetNeg", fcn_neg, 0),
        ("HugeFcnSetPos", fcn_pos, 12),
    ] {
        for bp in [None, Some("0")] {
            match bp {
                Some(v) => std::env::set_var("EVERYSTATE_BITPACK", v),
                None => std::env::remove_var("EVERYSTATE_BITPACK"),
            }
            let t0 = Instant::now();
            let (rc, out) = run_json(name, tla, cfg, &["-workers", "1"]);
            let elapsed = t0.elapsed();
            assert_eq!(rc, expect_rc, "R-05 {name} (bp={bp:?}) expected rc={expect_rc}, got {rc}: {out}");
            assert!(elapsed.as_secs_f64() < 2.0, "R-05 {name} (bp={bp:?}) took {:?}", elapsed);
        }
    }
}

#[test]
fn n1_parallel_json_printt_falls_back_cleanly_and_preserves_stderr() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&[
        "EVERYSTATE_BITPACK",
        "EVERYSTATE_PAR_MIN",
        "EVERYSTATE_PAR_CHUNK",
        "EVERYSTATE_STEP_CACHE",
    ]);

    let tla = r#"---- MODULE ParJsonPrint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..3
Next == x < 7 /\ x' = x + 1
Inv == PrintT(x)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    std::env::set_var("EVERYSTATE_BITPACK", "0");
    std::env::set_var("EVERYSTATE_PAR_MIN", "1");
    std::env::set_var("EVERYSTATE_PAR_CHUNK", "1");

    let (rc1, out1, err1) = run_json_with_err("ParJsonPrint", tla, cfg, &["-workers", "1"]);
    assert_eq!(rc1, 0, "seq json print failed: {out1}");
    assert!(out1.trim_start().starts_with('{') && out1.contains("\"status\":\"ok\""), "stdout must be clean JSON: {out1}");

    let (rc4, out4, err4) = run_json_with_err("ParJsonPrint", tla, cfg, &["-workers", "4"]);
    assert_eq!(rc4, 0, "par json print failed: {out4}");
    assert!(out4.trim_start().starts_with('{') && out4.contains("\"status\":\"ok\""), "parallel stdout must be clean JSON: {out4}");
    assert_eq!(extract_u64_field(&out4, "distinct"), Some(8));
    // Every state's PrintT(x) output must appear on stderr identically to sequential mode (none dropped).
    for expected in 0..=7 {
        let line = format!("{expected}\n");
        assert!(err4.contains(&line), "parallel -json dropped PrintT({expected}); stderr was:\n{err4}");
    }
    assert_eq!(err4, err1, "parallel -json PrintT stderr must match sequential output");
}

#[test]
fn f42_interval_and_inf_membership_matches_java_tlc() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&["EVERYSTATE_BITPACK"]);

    // Java TLC IntervalValue.member: empty intervals (lo > hi) return FALSE for any value,
    // while non-empty intervals error on non-integers and typed model values (and return FALSE
    // only for untyped model values).
    let ok_cases = [
        ("StrNotInEmptyIv", "EXTENDS Integers", "\"a\" \\notin 1..0", ""),
        ("StrNotInRevIv", "EXTENDS Integers", "\"a\" \\notin 5..2", ""),
        ("TypedMvNotInEmptyIv", "EXTENDS Integers\nCONSTANT T_1", "T_1 \\notin 1..0", "CONSTANT T_1 = T_1\n"),
        ("UntypedMvNotInIv", "EXTENDS Integers\nCONSTANT mv", "mv \\notin 1..2", "CONSTANT mv = mv\n"),
        ("UntypedMvNotInNat", "EXTENDS Naturals\nCONSTANT mv", "mv \\notin Nat", "CONSTANT mv = mv\n"),
    ];
    for (name, hdr, expr, extra_cfg) in ok_cases {
        let tla = format!("---- MODULE {name} ----\n{hdr}\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x = 0 /\\ ({expr})\n====\n");
        let cfg = format!("{extra_cfg}INIT Init\nNEXT Next\nINVARIANT Inv\n");
        for bp in [None, Some("0")] {
            match bp {
                Some(v) => std::env::set_var("EVERYSTATE_BITPACK", v),
                None => std::env::remove_var("EVERYSTATE_BITPACK"),
            }
            let (rc, out) = run_json(name, &tla, &cfg, &["-workers", "1"]);
            assert_eq!(rc, 0, "F-42 valid {name} (bp={bp:?}) expected exit 0: {out}");
        }
    }

    let err_cases = [
        ("StrInNonEmptyIv", "EXTENDS Integers", "\"a\" \\in 1..2", ""),
        ("StrNotInNonEmptyIv", "EXTENDS Integers", "\"a\" \\notin 1..2", ""),
        ("TypedMvNotInNonEmptyIv", "EXTENDS Integers\nCONSTANT T_1", "T_1 \\notin 1..2", "CONSTANT T_1 = T_1\n"),
        ("TypedMvNotInNat", "EXTENDS Naturals\nCONSTANT T_1", "T_1 \\notin Nat", "CONSTANT T_1 = T_1\n"),
    ];
    for (name, hdr, expr, extra_cfg) in err_cases {
        let tla = format!("---- MODULE {name} ----\n{hdr}\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x = 0 /\\ ({expr})\n====\n");
        let cfg = format!("{extra_cfg}INIT Init\nNEXT Next\nINVARIANT Inv\n");
        for bp in [None, Some("0")] {
            match bp {
                Some(v) => std::env::set_var("EVERYSTATE_BITPACK", v),
                None => std::env::remove_var("EVERYSTATE_BITPACK"),
            }
            let (rc, out) = run_json(name, &tla, &cfg, &["-workers", "1"]);
            assert!(rc != 0 && rc != 12, "F-42 error {name} (bp={bp:?}) must raise eval error, got rc={rc}: {out}");
        }
    }
}

#[test]
fn r14_is_finite_set_undecidable_symbolic_sets_raise_eval_error() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&["EVERYSTATE_BITPACK"]);

    let err_cases = [
        ("FinNatDiffNat", "EXTENDS Naturals, FiniteSets", "Inv == IsFiniteSet(Nat \\ Nat)"),
        ("NotFinNatDiffNat", "EXTENDS Naturals, FiniteSets", "Inv == ~IsFiniteSet(Nat \\ Nat)"),
        ("FinNatCapInt", "EXTENDS Integers, FiniteSets", "Inv == IsFiniteSet(Nat \\cap Int)"),
        ("FinFilterNat", "EXTENDS Naturals, FiniteSets", "Inv == IsFiniteSet({y \\in Nat : y < 0})"),
        ("FinHigherOrder", "EXTENDS Naturals, FiniteSets", "Apply(F(_), S) == F(S)\nInv == Apply(IsFiniteSet, Nat \\ Nat)"),
        ("FinInstance", "EXTENDS Naturals", "FS == INSTANCE FiniteSets\nInv == FS!IsFiniteSet(Nat \\ Nat)"),
    ];
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (name, hdr, def) in err_cases {
        let tla = format!("---- MODULE {name} ----\n{hdr}\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n{def}\n====\n");
        for bp in [None, Some("0")] {
            match bp {
                Some(v) => std::env::set_var("EVERYSTATE_BITPACK", v),
                None => std::env::remove_var("EVERYSTATE_BITPACK"),
            }
            let (rc, out) = run_json(name, &tla, cfg, &["-workers", "1"]);
            assert!(rc != 0 && rc != 12, "R-14 {name} (bp={bp:?}) must raise eval error, got rc={rc}: {out}");
        }
    }

    // Decidable symbolic finiteness cases still match Java TLC (exit 0).
    let ok_tla = r#"---- MODULE DecidableFinite ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv ==
  /\ x = 0
  /\ ~IsFiniteSet(Nat)
  /\ IsFiniteSet({1, 2})
  /\ ~IsFiniteSet(Nat \ {1})
  /\ ~IsFiniteSet(Nat \ {})
  /\ IsFiniteSet({1, 2} \ Nat)
  /\ IsFiniteSet(Nat \cap {1, 2})
  /\ IsFiniteSet([Nat -> {0}])
====
"#;
    for bp in [None, Some("0")] {
        match bp {
            Some(v) => std::env::set_var("EVERYSTATE_BITPACK", v),
            None => std::env::remove_var("EVERYSTATE_BITPACK"),
        }
        let (rc, out) = run_json("DecidableFinite", ok_tla, cfg, &["-workers", "1"]);
        assert_eq!(rc, 0, "R-14 decidable cases (bp={bp:?}) must pass: {out}");
    }
}

#[test]
fn r15_ksubset_singleton_and_unknown_base_equality() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&["EVERYSTATE_BITPACK"]);
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    // R-15 exact repro: S = [Nat -> {0}] has cardinality 1, so kSubset(2, S) = {} = kSubset(3, S).
    let ne_tla = r#"---- MODULE KSubSingletonNe ----
EXTENDS Naturals, FiniteSetsExt
VARIABLE x
S == [Nat -> {0}]
Init == x = 0
Next == UNCHANGED x
Inv == kSubset(2, S) # kSubset(3, S)
====
"#;
    for bp in [None, Some("0")] {
        match bp {
            Some(v) => std::env::set_var("EVERYSTATE_BITPACK", v),
            None => std::env::remove_var("EVERYSTATE_BITPACK"),
        }
        let (rc, out) = run_json("KSubSingletonNe", ne_tla, cfg, &["-workers", "1"]);
        assert_eq!(rc, 12, "R-15 kSubset(2, [Nat -> {{0}}]) # kSubset(3, [Nat -> {{0}}]) must violate Inv (rc=12), got {rc}: {out}");
    }

    let ok_tla = r#"---- MODULE KSubSingletonEq ----
EXTENDS Naturals, FiniteSetsExt
VARIABLE x
S == [Nat -> {0}]
Init == x = 0
Next == UNCHANGED x
Inv ==
  /\ x = 0
  /\ kSubset(2, S) = kSubset(3, S)
  /\ kSubset(2, S) = {}
  /\ kSubset(1, S) # kSubset(2, S)
  /\ kSubset(2, Nat) # kSubset(3, Nat)
  /\ kSubset(2, Nat) = kSubset(2, Nat)
====
"#;
    for bp in [None, Some("0")] {
        match bp {
            Some(v) => std::env::set_var("EVERYSTATE_BITPACK", v),
            None => std::env::remove_var("EVERYSTATE_BITPACK"),
        }
        let (rc, out) = run_json("KSubSingletonEq", ok_tla, cfg, &["-workers", "1"]);
        assert_eq!(rc, 0, "R-15 valid kSubset equalities (bp={bp:?}) must pass: {out}");
    }

    // Unknown-cardinality symbolic base must raise an eval error rather than concluding inequality.
    let unk_tla = r#"---- MODULE KSubUnknownBase ----
EXTENDS Naturals, FiniteSetsExt
VARIABLE x
S == {y \in Nat : y = 1}
Init == x = 0
Next == UNCHANGED x
Inv == kSubset(2, S) # kSubset(3, S)
====
"#;
    std::env::remove_var("EVERYSTATE_BITPACK");
    let (rc_u, out_u) = run_json("KSubUnknownBase", unk_tla, cfg, &["-workers", "1"]);
    assert!(rc_u != 0 && rc_u != 12, "R-15 unknown-base kSubset inequality must error, got rc={rc_u}: {out_u}");
}

#[test]
fn r20_compositional_constant_assume_accepted_and_nonconstant_rejected() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::capture(&["EVERYSTATE_BITPACK", "EVERYSTATE_DEBUG_ASSUMES"]);
    std::env::remove_var("EVERYSTATE_BITPACK");
    std::env::remove_var("EVERYSTATE_DEBUG_ASSUMES");

    // R-20 exact repro: Keep ignores its parameter, so Keep(x) has compositional level 0.
    let keep_tla = r#"---- MODULE KeepAssumeConst ----
VARIABLE x
Keep(a) == TRUE
ASSUME Keep(x)
Init == x = 0
Next == UNCHANGED x
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let (rc, out) = run_json("KeepAssumeConst", keep_tla, cfg, &["-workers", "1"]);
    assert_eq!(rc, 0, "R-20 Keep(a)==TRUE; ASSUME Keep(x) must exit 0: {out}");
    let (rc_s, out_s) = run_json("KeepAssumeConst", keep_tla, cfg, &["--strict-sany", "-workers", "1"]);
    assert_eq!(rc_s, 0, "R-20 --strict-sany must also exit 0: {out_s}");

    // Non-constant short-circuited ASSUME must still fail at SANY level checking with exit 150.
    let bad_tla = r#"---- MODULE NonConstAssume ----
VARIABLE x
ASSUME TRUE \/ x = 0
Init == x = 0
Next == UNCHANGED x
====
"#;
    let (rc_b, out_b) = run_json("NonConstAssume", bad_tla, cfg, &["-workers", "1"]);
    assert_eq!(rc_b, 150, "R-20 ASSUME TRUE \\/ x = 0 must exit 150, got {rc_b}: {out_b}");
}
