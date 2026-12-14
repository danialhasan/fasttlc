//! Runtime values. Functions are kept in canonical form: domain 1..n => Tuple, non-empty all-string
//! domain => Record, anything else => Fcn. Sets are an explicit sorted vector or a symbolic set.
use crate::ast::N;
use crate::eval::{ev, Closure, Ctx, DefRef, Lazy, LazyFcn, StateRef};
use crate::intern::*;
use std::cell::{Cell, OnceCell};
use std::cmp::Ordering;
use std::rc::Rc;

#[derive(Clone)]
pub enum Value {
    Undef,
    Bool(bool),
    Int(i64),
    Str(StrId),
    Model(StrId),
    Tuple(Rc<TupleV>),
    Record(Rc<RecordV>),
    Fcn(Rc<FcnV>),
    Set(Rc<SetV>),
    Closure(Rc<Closure>),
    DefRef(Rc<DefRef>),
    LazyFcn(Rc<LazyFcn>),
    Thunk(Rc<Lazy>),
}

/// A sequence / tuple. `h` caches the fingerprint hash of the value (0 = not computed yet); `canon`
/// marks a value interned by `hashcons` (0 = not interned; see `hashcons::Canon`).
pub struct TupleV {
    pub e: Vec<Value>,
    pub h: Cell<u64>,
    pub h_hi: Cell<u64>,
    pub canon: Cell<u64>,
}
impl TupleV {
    #[inline]
    pub fn rc(e: Vec<Value>) -> Rc<TupleV> {
        Rc::new(TupleV { e, h: Cell::new(0), h_hi: Cell::new(0), canon: Cell::new(0) })
    }
    #[inline]
    pub fn clear_hash(&self) {
        self.h.set(0);
        self.h_hi.set(0);
    }
}
impl std::ops::Deref for TupleV {
    type Target = Vec<Value>;
    #[inline]
    fn deref(&self) -> &Vec<Value> {
        &self.e
    }
}

pub struct RecordV {
    pub names: Rc<Vec<StrId>>, // sorted by string id
    pub vals: Vec<Value>,
    pub h: Cell<u64>,
    pub h_hi: Cell<u64>,
    pub canon: Cell<u64>,
}
impl RecordV {
    #[inline]
    pub fn new(names: Rc<Vec<StrId>>, vals: Vec<Value>) -> RecordV {
        RecordV { names, vals, h: Cell::new(0), h_hi: Cell::new(0), canon: Cell::new(0) }
    }
    #[inline]
    pub fn clear_hash(&self) {
        self.h.set(0);
        self.h_hi.set(0);
    }
    #[inline]
    pub fn get(&self, name: StrId) -> Option<&Value> {
        self.names.iter().position(|n| *n == name).map(|i| &self.vals[i])
    }
}
pub struct FcnV {
    pub dom: Rc<Vec<Value>>, // sorted, deduplicated
    pub vals: Vec<Value>,
    pub h: Cell<u64>,
    pub h_hi: Cell<u64>,
    pub canon: Cell<u64>,
}
impl FcnV {
    #[inline]
    pub fn new(dom: Rc<Vec<Value>>, vals: Vec<Value>) -> FcnV {
        FcnV { dom, vals, h: Cell::new(0), h_hi: Cell::new(0), canon: Cell::new(0) }
    }
    #[inline]
    pub fn clear_hash(&self) {
        self.h.set(0);
        self.h_hi.set(0);
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Inf {
    Nat,
    Int,
    Real,
    String,
}

pub struct FilterSet {
    pub s: Rc<SetV>,
    pub node: N, // the SetFilter node
    pub ctx: Option<Rc<Ctx>>,
    pub cur: StateRef,
    pub nxt: Option<StateRef>,
}

pub enum SetK {
    Enum(Vec<Value>),
    Interval(i64, i64),
    Subset(Rc<SetV>),
    FcnSet(Rc<SetV>, Rc<SetV>),
    RecSet(Rc<Vec<StrId>>, Vec<Rc<SetV>>),
    Cross(Vec<Rc<SetV>>),
    Seq(Rc<SetV>),
    Inf(Inf),
    Any,
    KSubset(i64, Rc<SetV>),
    // TLC's lazy SetCup / SetCap / SetDiff / SetPred values
    Cup(Rc<SetV>, Rc<SetV>),
    Cap(Rc<SetV>, Rc<SetV>),
    Diff(Rc<SetV>, Rc<SetV>),
    Union(Vec<Rc<SetV>>),
    Filter(Box<FilterSet>),
}

pub struct SetV {
    pub k: SetK,
    cache: OnceCell<Vec<Value>>,
    shape: OnceCell<FcnShape>,
    h: Cell<u64>,
    h_hi: Cell<u64>,
    pub canon: Cell<u64>,
}

thread_local! {
    static EMPTY_TUPLE: Value = Value::Tuple(TupleV::rc(Vec::new()));
    static EMPTY_SET: Rc<SetV> = Rc::new(SetV::new(SetK::Enum(Vec::new())));
}
pub fn empty_tuple() -> Value {
    EMPTY_TUPLE.with(|v| v.clone())
}
pub fn empty_set() -> Rc<SetV> {
    EMPTY_SET.with(|v| v.clone())
}

impl SetV {
    pub fn new(k: SetK) -> SetV {
        SetV { k, cache: OnceCell::new(), shape: OnceCell::new(), h: Cell::new(0), h_hi: Cell::new(0), canon: Cell::new(0) }
    }
    pub fn of(elems: Vec<Value>) -> Value {
        Value::Set(Rc::new(SetV::new(SetK::Enum(elems))))
    }
    /// The canonical shape of functions whose domain is this set (cached: it is shared by all such functions).
    pub fn fcn_shape(&self) -> R<&FcnShape> {
        if let Some(s) = self.shape.get() {
            return Ok(s);
        }
        let sh = FcnShape::of(self.elems()?);
        let _ = self.shape.set(sh);
        Ok(self.shape.get().unwrap())
    }
    #[inline]
    pub fn reducible(&self) -> bool {
        matches!(self.k, SetK::Enum(_) | SetK::Interval(..))
    }
    /// Cheap exact cardinality without enumerating any sub-expression (None when unknown or infinite).
    pub fn cheap_exact_size(&self) -> Option<i64> {
        if let Some(c) = self.cache.get() {
            return Some(c.len() as i64);
        }
        match &self.k {
            SetK::Enum(e) => Some(e.len() as i64),
            SetK::Interval(lo, hi) => Some(if hi < lo {
                0
            } else {
                ((*hi as i128) - (*lo as i128) + 1).min(i64::MAX as i128) as i64
            }),
            SetK::Subset(b) => {
                let n = b.cheap_exact_size()?;
                Some(if n >= 62 { i64::MAX } else { 1i64 << n })
            }
            SetK::FcnSet(d, r) => {
                if d.is_provably_empty() {
                    return Some(1);
                }
                if r.is_provably_empty() && d.is_provably_nonempty() {
                    return Some(0);
                }
                if r.is_provably_singleton() && d.is_provably_nonempty() {
                    return Some(1);
                }
                let dv = d.cheap_exact_size()?;
                let rv = r.cheap_exact_size()?;
                Some(if dv == 0 {
                    1
                } else if rv == 0 {
                    0
                } else if rv == 1 {
                    1
                } else {
                    rv.checked_pow(dv.min(u32::MAX as i64) as u32).unwrap_or(i64::MAX)
                })
            }
            SetK::RecSet(_, s) | SetK::Cross(s) => {
                if s.iter().any(|x| x.is_provably_empty()) {
                    return Some(0);
                }
                let mut n: i64 = 1;
                for x in s {
                    let sz = x.cheap_exact_size()?;
                    if sz == 0 {
                        return Some(0);
                    }
                    n = n.saturating_mul(sz);
                }
                Some(n)
            }
            SetK::Seq(b) if b.is_provably_empty() => Some(1),
            SetK::KSubset(k, _) if *k < 0 => Some(0),
            SetK::KSubset(0, _) => Some(1),
            SetK::KSubset(k, b) => {
                let n = b.cheap_exact_size()? as i128;
                let kv = *k as i128;
                if kv > n {
                    return Some(0);
                }
                let kmin = kv.min(n - kv);
                let mut c: i128 = 1;
                for i in 0..kmin {
                    c = c * (n - i) / (i + 1);
                    if c > i64::MAX as i128 {
                        return Some(i64::MAX);
                    }
                }
                Some(c as i64)
            }
            SetK::Cup(a, b) if a.is_provably_empty() && b.is_provably_empty() => Some(0),
            SetK::Cap(a, b) if a.is_provably_empty() || b.is_provably_empty() => Some(0),
            SetK::Diff(a, _) if a.is_provably_empty() => Some(0),
            SetK::Union(ss) if ss.iter().all(|x| x.is_provably_empty()) => Some(0),
            SetK::Filter(f) if f.s.is_provably_empty() || filter_pred_is_false(f) => Some(0),
            _ => None,
        }
    }
    /// Is the set provably empty without enumerating infinite sub-expressions?
    pub fn is_provably_empty(&self) -> bool {
        if let Some(c) = self.cache.get() {
            return c.is_empty();
        }
        match &self.k {
            SetK::Enum(e) => e.is_empty(),
            SetK::Interval(lo, hi) => *hi < *lo,
            SetK::Subset(_) | SetK::Seq(_) | SetK::Inf(_) | SetK::Any => false,
            SetK::FcnSet(d, r) => r.is_provably_empty() && d.is_provably_nonempty(),
            SetK::RecSet(_, s) | SetK::Cross(s) => s.iter().any(|x| x.is_provably_empty()),
            SetK::KSubset(k, b) => {
                *k < 0
                    || (*k > 0 && b.is_provably_empty())
                    || (*k > 1 && b.is_provably_singleton())
                    || (*k > 0 && b.cheap_exact_size().is_some_and(|n| n < *k))
            }
            SetK::Cup(a, b) => a.is_provably_empty() && b.is_provably_empty(),
            SetK::Cap(a, b) => a.is_provably_empty() || b.is_provably_empty(),
            SetK::Diff(a, _) => a.is_provably_empty(),
            SetK::Union(ss) => ss.iter().all(|x| x.is_provably_empty()),
            SetK::Filter(f) => f.s.is_provably_empty() || filter_pred_is_false(f),
        }
    }
    /// Is the set provably non-empty without enumerating infinite sub-expressions?
    pub fn is_provably_nonempty(&self) -> bool {
        if let Some(c) = self.cache.get() {
            return !c.is_empty();
        }
        match &self.k {
            SetK::Enum(e) => !e.is_empty(),
            SetK::Interval(lo, hi) => *hi >= *lo,
            SetK::Subset(_) | SetK::Seq(_) | SetK::Inf(_) | SetK::Any => true,
            SetK::FcnSet(d, r) => d.is_provably_empty() || r.is_provably_nonempty(),
            SetK::RecSet(_, s) | SetK::Cross(s) => s.iter().all(|x| x.is_provably_nonempty()),
            SetK::KSubset(k, b) => {
                *k == 0
                    || (*k == 1 && b.is_provably_nonempty())
                    || (*k == 2 && b.has_at_least_two())
                    || (*k > 0 && (b.is_provably_infinite() || b.cheap_exact_size().is_some_and(|n| n >= *k)))
            }
            SetK::Cup(a, b) => a.is_provably_nonempty() || b.is_provably_nonempty(),
            SetK::Union(ss) => ss.iter().any(|x| x.is_provably_nonempty()),
            SetK::Cap(..) | SetK::Diff(..) | SetK::Filter(_) => false,
        }
    }
    /// Is the set provably a singleton (cardinality == 1) without enumerating infinite sets?
    pub fn is_provably_singleton(&self) -> bool {
        if let Some(c) = self.cache.get() {
            return c.len() == 1;
        }
        match &self.k {
            SetK::Enum(e) => e.len() == 1,
            SetK::Interval(lo, hi) => *lo == *hi,
            SetK::Subset(b) => b.is_provably_empty(),
            SetK::FcnSet(d, r) => d.is_provably_empty() || (d.is_provably_nonempty() && r.is_provably_singleton()),
            SetK::RecSet(_, s) | SetK::Cross(s) => s.iter().all(|x| x.is_provably_singleton()),
            SetK::Seq(b) => b.is_provably_empty(),
            SetK::KSubset(0, _) => true,
            SetK::KSubset(1, b) => b.is_provably_singleton(),
            _ => false,
        }
    }
    fn has_at_least_two(&self) -> bool {
        if let Some(c) = self.cache.get() {
            return c.len() >= 2;
        }
        match &self.k {
            SetK::Enum(e) => e.len() >= 2,
            SetK::Interval(lo, hi) => (*hi as i128) - (*lo as i128) >= 1,
            SetK::Subset(b) => b.is_provably_nonempty(),
            SetK::Seq(b) => b.is_provably_nonempty(),
            SetK::Inf(_) | SetK::Any => true,
            SetK::FcnSet(d, r) => d.is_provably_nonempty() && r.has_at_least_two(),
            SetK::RecSet(_, s) | SetK::Cross(s) => s.iter().all(|x| x.is_provably_nonempty()) && s.iter().any(|x| x.has_at_least_two()),
            SetK::Cup(a, b) => a.has_at_least_two() || b.has_at_least_two(),
            SetK::Union(ss) => ss.iter().any(|x| x.has_at_least_two()),
            _ => false,
        }
    }
    /// Is the set provably infinite?
    pub fn is_provably_infinite(&self) -> bool {
        match &self.k {
            SetK::Inf(_) | SetK::Any => true,
            SetK::Subset(b) => b.is_provably_infinite(),
            SetK::Seq(b) => b.is_provably_nonempty(),
            SetK::FcnSet(d, r) => {
                if d.is_provably_empty() || r.is_provably_empty() || r.is_provably_singleton() {
                    false
                } else {
                    (d.is_provably_nonempty() && r.is_provably_infinite())
                        || (d.is_provably_infinite() && r.has_at_least_two())
                }
            }
            SetK::RecSet(_, s) | SetK::Cross(s) => {
                s.iter().all(|x| x.is_provably_nonempty()) && s.iter().any(|x| x.is_provably_infinite())
            }
            SetK::KSubset(k, b) => *k > 0 && b.is_provably_infinite(),
            SetK::Cup(a, b) => a.is_provably_infinite() || b.is_provably_infinite(),
            SetK::Union(ss) => ss.iter().any(|x| x.is_provably_infinite()),
            SetK::Diff(a, b) => a.is_provably_infinite() && b.finite(),
            SetK::Enum(_) | SetK::Interval(..) | SetK::Cap(..) | SetK::Filter(_) => false,
        }
    }
    /// Checked finiteness matching Java TLC semantics: returns `Ok(true)` when provably finite,
    /// `Ok(false)` when provably infinite, and an evaluation error when finiteness cannot be
    /// determined (such as `Nat \ Nat`, `Nat \cap Int`, or non-trivially-empty filters over
    /// infinite sets).
    pub fn is_finite_checked(&self) -> R<bool> {
        if self.is_provably_empty() || self.is_provably_singleton() {
            return Ok(true);
        }
        match &self.k {
            SetK::Enum(_) | SetK::Interval(..) => Ok(true),
            SetK::Subset(b) => b.is_finite_checked(),
            SetK::FcnSet(d, r) => {
                if d.is_provably_empty()
                    || (r.is_provably_empty() && d.is_provably_nonempty())
                    || r.is_provably_singleton()
                {
                    return Ok(true);
                }
                if (d.is_provably_nonempty() && r.is_provably_infinite())
                    || (d.is_provably_infinite() && r.has_at_least_two())
                {
                    return Ok(false);
                }
                let fd = d.is_finite_checked()?;
                if fd && matches!(d.size(), Ok(0)) {
                    return Ok(true);
                }
                let fr = r.is_finite_checked()?;
                if fr {
                    if fd {
                        return Ok(true);
                    }
                    return Ok(r.size()? <= 1);
                }
                Ok(false)
            }
            SetK::RecSet(_, s) | SetK::Cross(s) => {
                let mut all_finite = true;
                let mut first_err: Option<Box<Fail>> = None;
                for x in s {
                    if x.is_provably_empty() {
                        return Ok(true);
                    }
                    match x.is_finite_checked() {
                        Ok(true) => {
                            if matches!(x.size(), Ok(0)) {
                                return Ok(true);
                            }
                        }
                        Ok(false) => all_finite = false,
                        Err(e) => {
                            all_finite = false;
                            if first_err.is_none() {
                                first_err = Some(e);
                            }
                        }
                    }
                }
                if all_finite {
                    Ok(true)
                } else if let Some(e) = first_err {
                    Err(e)
                } else {
                    Ok(false)
                }
            }
            SetK::Seq(b) => {
                if b.is_provably_empty() {
                    Ok(true)
                } else if b.is_provably_nonempty() {
                    Ok(false)
                } else if b.is_finite_checked()? {
                    Ok(b.size()? == 0)
                } else {
                    Ok(false)
                }
            }
            SetK::Inf(_) | SetK::Any => Ok(false),
            SetK::KSubset(k, b) => {
                if *k <= 0 || b.is_provably_empty() || b.is_provably_singleton() {
                    Ok(true)
                } else {
                    b.is_finite_checked()
                }
            }
            SetK::Cup(a, b) => match (a.is_finite_checked(), b.is_finite_checked()) {
                (Ok(false), _) | (_, Ok(false)) => Ok(false),
                (Ok(true), Ok(true)) => Ok(true),
                (Err(e), _) | (_, Err(e)) => Err(e),
            },
            SetK::Cap(a, b) => {
                let fa = a.is_finite_checked();
                if matches!(fa, Ok(true)) {
                    return Ok(true);
                }
                let fb = b.is_finite_checked();
                if matches!(fb, Ok(true)) {
                    return Ok(true);
                }
                if let Err(e) = fa {
                    return Err(e);
                }
                if let Err(e) = fb {
                    return Err(e);
                }
                eval_err(format!("Cannot determine finiteness of the set {}.", self.desc()))
            }
            SetK::Diff(a, b) => {
                if a.is_finite_checked()? {
                    return Ok(true);
                }
                match b.is_finite_checked() {
                    Ok(true) => Ok(false),
                    _ => eval_err(format!("Cannot determine finiteness of the set {}.", self.desc())),
                }
            }
            SetK::Union(ss) => {
                let mut first_err: Option<Box<Fail>> = None;
                for x in ss {
                    match x.is_finite_checked() {
                        Ok(true) => {}
                        Ok(false) => return Ok(false),
                        Err(e) => {
                            if first_err.is_none() {
                                first_err = Some(e);
                            }
                        }
                    }
                }
                match first_err {
                    Some(e) => Err(e),
                    None => Ok(true),
                }
            }
            SetK::Filter(f) => {
                if filter_pred_is_false(f) {
                    return Ok(true);
                }
                if f.s.is_finite_checked()? {
                    Ok(true)
                } else {
                    eval_err(format!("Cannot determine finiteness of the set {}.", self.desc()))
                }
            }
        }
    }
    /// Is the set provably finite? Handles empty-domain/empty-factor/singleton-codomain symbolic
    /// sets as well as enumerable sets and k-subsets of finite sets.
    pub fn finite(&self) -> bool {
        matches!(self.is_finite_checked(), Ok(true))
    }
    pub fn enumerable(&self) -> bool {
        if self.is_provably_empty() {
            return true;
        }
        match &self.k {
            SetK::Enum(_) | SetK::Interval(..) => true,
            SetK::Subset(b) => b.enumerable(),
            SetK::FcnSet(d, r) => {
                d.is_provably_empty()
                    || (r.is_provably_empty() && d.is_provably_nonempty())
                    || (d.enumerable() && r.enumerable())
            }
            SetK::RecSet(_, s) | SetK::Cross(s) => {
                s.iter().any(|x| x.is_provably_empty()) || s.iter().all(|x| x.enumerable())
            }
            SetK::Seq(b) => b.is_provably_empty(),
            SetK::Inf(_) | SetK::Any => false,
            SetK::KSubset(k, b) => *k <= 0 || b.is_provably_empty(), // kSubset(0, S) = {{}}; k < 0 or empty base => {}
            SetK::Cup(a, b) => a.enumerable() && b.enumerable(),
            SetK::Cap(a, b) => a.enumerable() || b.enumerable(),
            SetK::Diff(a, _) => a.enumerable(),
            SetK::Union(ss) => ss.iter().all(|x| x.enumerable()),
            SetK::Filter(f) => f.s.enumerable() || filter_pred_is_false(f),
        }
    }
    pub fn size(&self) -> R<i64> {
        if self.is_provably_empty() {
            return Ok(0);
        }
        Ok(match &self.k {
            SetK::Enum(e) => e.len() as i64,
            SetK::Interval(lo, hi) => {
                if hi < lo {
                    0
                } else {
                    ((*hi as i128) - (*lo as i128) + 1).min(i64::MAX as i128) as i64
                }
            }
            SetK::Subset(b) => {
                let n = b.size()?;
                if n >= 62 { i64::MAX } else { 1i64 << n }
            }
            SetK::FcnSet(d, r) => {
                if d.is_provably_empty() {
                    return Ok(1);
                }
                if r.is_provably_empty() && d.is_provably_nonempty() {
                    return Ok(0);
                }
                if r.is_provably_singleton() && d.is_provably_nonempty() {
                    return Ok(1);
                }
                let (rv, dv) = (r.size()?, d.size()?);
                if dv == 0 {
                    1
                } else if rv == 0 {
                    0
                } else if rv == 1 {
                    1
                } else {
                    rv.checked_pow(dv.min(u32::MAX as i64) as u32).unwrap_or(i64::MAX)
                }
            }
            SetK::RecSet(_, s) | SetK::Cross(s) => {
                if s.iter().any(|x| x.is_provably_empty()) {
                    return Ok(0);
                }
                let mut n: i64 = 1;
                for x in s {
                    let sz = x.size()?;
                    if sz == 0 {
                        return Ok(0);
                    }
                    n = n.saturating_mul(sz);
                }
                n
            }
            SetK::Seq(b) if b.is_provably_empty() => 1,
            SetK::KSubset(k, _) if *k < 0 => 0,
            SetK::KSubset(0, _) => 1,
            SetK::KSubset(k, b) if *k > 0 && b.finite() => {
                // n choose k, through the short side of Pascal's triangle
                let n = b.size()? as i128;
                let k = (*k as i128).min(n - *k as i128);
                if k < 0 {
                    return Ok(0);
                }
                let mut c: i128 = 1;
                for i in 0..k {
                    c = c * (n - i) / (i + 1);
                    if c > i64::MAX as i128 {
                        return Ok(i64::MAX);
                    }
                }
                c as i64
            }
            _ => self.elems()?.len() as i64,
        })
    }
    fn is_derived(&self) -> bool {
        matches!(self.k, SetK::Cup(..) | SetK::Cap(..) | SetK::Diff(..) | SetK::Union(_) | SetK::Filter(_))
    }
    pub fn contains(&self, v: &Value) -> R<bool> {
        match &self.k {
            SetK::Enum(e) => Ok(bsearch(e, v)?.is_some()),
            SetK::Interval(lo, hi) => match v {
                Value::Int(i) => Ok(i >= lo && i <= hi),
                _ => {
                    // Matches Java TLC IntervalValue.member: empty intervals (lo > hi) and untyped
                    // model values return FALSE; non-integers and typed model values against a
                    // non-empty interval raise an evaluation error.
                    if hi < lo || matches!(v, Value::Model(m) if model_type(*m).is_none()) {
                        Ok(false)
                    } else {
                        eval_err(format!("Attempted to check if the value:\n{}\nis in the integer interval {}", fmt(v), fmt_set(self)))
                    }
                }
            },
            SetK::Subset(base) => {
                let s = match v {
                    Value::Set(s) => s,
                    _ => return eval_err(format!("Attempted to check if the non-set value:\n{}\nis in {}", fmt(v), fmt_set(self))),
                };
                if !s.enumerable() {
                    return eval_err("Attempted to check if a non-enumerable set is an element of SUBSET".into());
                }
                for x in s.elems()? {
                    if !base.contains(x)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            SetK::FcnSet(dom, rng) => {
                // the common shape, a function whose domain is literally the set's (scalars in the same
                // order), without building the domain as a set
                let same_dom = match (v, &dom.k) {
                    (Value::Fcn(f), SetK::Enum(e)) => f.dom.len() == e.len() && f.dom.iter().zip(e.iter()).all(|(x, y)| scalar_cmp(x, y) == Some(Ordering::Equal)),
                    (Value::Tuple(t), SetK::Interval(1, hi)) => t.len() as i64 == *hi,
                    _ => false,
                };
                if same_dom {
                    for x in fcn_values(v)? {
                        if !rng.contains(x)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                let d = match domain_of(v) {
                    None => {
                        return match v {
                            Value::Model(m) => {
                                if model_type(*m).is_none() {
                                    Ok(false)
                                } else {
                                    eval_err(format!("Attempted to check if the typed model value {} is an element of\n{}", str_of(*m), fmt_set(self)))
                                }
                            }
                            Value::Set(_) | Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::Undef => {
                                eval_err(format!("Attempted to check if \n{}\nwhich is not a TLC function value, is in the set of functions:\n{}", fmt(v), fmt_set(self)))
                            }
                            _ => Ok(false),
                        };
                    }
                    Some(d) => d,
                };
                if !set_eq(&d, dom)? {
                    return Ok(false);
                }
                for x in fcn_values(v)? {
                    if !rng.contains(x)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            SetK::RecSet(names, sets) => {
                let r = match v {
                    Value::Record(r) => r,
                    // Empty tuple `<<>>` is the empty function / empty record in TLA+ (0 fields).
                    Value::Tuple(t) if t.is_empty() => return Ok(names.is_empty()),
                    Value::Model(m) => {
                        return if model_type(*m).is_none() {
                            Ok(false)
                        } else {
                            eval_err(format!("Attempted to check if the typed model value {} is an element of\n{}", str_of(*m), fmt_set(self)))
                        };
                    }
                    _ => return eval_err(format!("Attempted to check if non-record\n{}\nis in the set of records:\n{}", fmt(v), fmt_set(self))),
                };
                if r.names.len() != names.len() || r.names[..] != names[..] {
                    return Ok(false);
                }
                for (s, val) in sets.iter().zip(r.vals.iter()) {
                    if !s.contains(val)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            SetK::Cross(sets) => {
                let t = match v {
                    Value::Tuple(t) => t,
                    Value::Fcn(f) if f.dom.iter().all(|d| matches!(d, Value::Int(_))) => return Ok(false),
                    Value::Model(m) => {
                        return if model_type(*m).is_none() {
                            Ok(false)
                        } else {
                            eval_err(format!("Attempted to check if the typed model value {} is an element of\n{}", str_of(*m), fmt_set(self)))
                        };
                    }
                    _ => return eval_err(format!("Attempted to check if non-tuple\n{}\nis in the Cartesian product:\n{}", fmt(v), fmt_set(self))),
                };
                if t.len() != sets.len() {
                    return Ok(false);
                }
                for i in 0..sets.len() {
                    if !sets[i].contains(&t[i])? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            SetK::Seq(base) => {
                let t = match v {
                    Value::Tuple(t) => t,
                    Value::Model(m) => {
                        return if model_type(*m).is_none() {
                            Ok(false)
                        } else {
                            eval_err(format!("Attempted to check if the typed model value {} is an element of\n{}", str_of(*m), fmt_set(self)))
                        };
                    }
                    _ => return eval_err(format!("Attempted to check if the value:\n{}\nis in {}", fmt(v), fmt_set(self))),
                };
                for x in t.iter() {
                    if !base.contains(x)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            SetK::Inf(kind) => {
                let ok = match (kind, v) {
                    (Inf::Nat, Value::Int(i)) => *i >= 0,
                    (Inf::Int, Value::Int(_)) | (Inf::Real, Value::Int(_)) | (Inf::String, Value::Str(_)) => true,
                    (_, Value::Model(m)) if model_type(*m).is_none() => false,
                    _ => return eval_err(format!("Attempted to check if the value:\n{}\nis in {}.", fmt(v), fmt_set(self))),
                };
                Ok(ok)
            }
            SetK::Any => Ok(true),
            SetK::KSubset(k, base) => {
                let s = match v {
                    Value::Set(s) => s,
                    _ => return eval_err(format!("Attempted to check if the non-set value:\n{}\nis in {}", fmt(v), fmt_set(self))),
                };
                if !s.enumerable() {
                    return Ok(false);
                }
                let e = s.elems()?;
                if e.len() as i64 != *k {
                    return Ok(false);
                }
                for x in e {
                    if !base.contains(x)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => {
                if let Some(c) = self.cache.get() {
                    return Ok(bsearch(c, v)?.is_some());
                }
                match &self.k {
                    SetK::Cup(a, b) => Ok(a.contains(v)? || b.contains(v)?),
                    SetK::Cap(a, b) => Ok(a.contains(v)? && b.contains(v)?),
                    SetK::Diff(a, b) => Ok(a.contains(v)? && !b.contains(v)?),
                    SetK::Union(ss) => {
                        for x in ss {
                            if x.contains(v)? {
                                return Ok(true);
                            }
                        }
                        Ok(false)
                    }
                    SetK::Filter(f) => Ok(f.s.contains(v)? && ev().filter_test(f, v)?),
                    _ => unreachable!(),
                }
            }
        }
    }

    /// Normalized (sorted, duplicate-free) elements; fails if the set is not enumerable.
    pub fn elems(&self) -> R<&[Value]> {
        if let SetK::Enum(e) = &self.k {
            return Ok(e);
        }
        if let Some(c) = self.cache.get() {
            return Ok(c);
        }
        let v = self.compute()?;
        let _ = self.cache.set(v);
        Ok(self.cache.get().unwrap())
    }

    /// The number of elements `compute` is about to build for this set of functions, set of records or
    /// product (`what`), from the sizes of its components and before any of them is enumerated; None
    /// when a component has no size (enumerating it then reports that). More than 50 million is an error.
    fn enum_size(&self, what: &str) -> R<Option<usize>> {
        match self.size() {
            Ok(n) if n > 50_000_000 => eval_err(format!("Attempted to enumerate {} with {} elements; this is too large.", what, if n == i64::MAX { "more than 9e18".to_string() } else { n.to_string() })),
            Ok(n) => Ok(Some(n as usize)),
            Err(_) => Ok(None),
        }
    }

    fn compute(&self) -> R<Vec<Value>> {
        match &self.k {
            SetK::Enum(_) => unreachable!(),
            SetK::Interval(lo, hi) => Ok((*lo..=*hi).map(Value::Int).collect()),
            SetK::Subset(base) => {
                let b = base.elems()?;
                let n = b.len();
                if n > 26 {
                    return eval_err(format!("Attempted to enumerate SUBSET of a set with {} elements; this is too large.", n));
                }
                let mut out: Vec<Value> = Vec::with_capacity(1usize << n);
                // by size, then lexicographic: this is the normalized set order
                let mut idx: Vec<usize> = Vec::new();
                fn rec(b: &[Value], n: usize, start: usize, k: usize, idx: &mut Vec<usize>, out: &mut Vec<Value>) {
                    if k == 0 {
                        out.push(SetV::of(idx.iter().map(|&i| b[i].clone()).collect()));
                        return;
                    }
                    let mut i = start;
                    while i + k <= n {
                        idx.push(i);
                        rec(b, n, i + 1, k - 1, idx, out);
                        idx.pop();
                        i += 1;
                    }
                }
                for k in 0..=n {
                    rec(b, n, 0, k, &mut idx, &mut out);
                }
                Ok(out)
            }
            SetK::FcnSet(dom, rng) => {
                if dom.is_provably_empty() {
                    return Ok(vec![empty_tuple()]);
                }
                if rng.is_provably_empty() && dom.is_provably_nonempty() {
                    return Ok(vec![]);
                }
                self.enum_size("a set of functions")?;
                let d = dom.elems()?;
                if d.is_empty() {
                    return Ok(vec![empty_tuple()]);
                }
                let r = rng.elems()?;
                let n = d.len();
                if r.is_empty() {
                    return Ok(vec![]);
                }
                let total = (r.len() as f64).powi(n as i32);
                let mut out = Vec::with_capacity(total as usize);
                let mut idx = vec![0usize; n];
                let shape = dom.fcn_shape()?;
                loop {
                    out.push(shape.make(idx.iter().map(|&i| r[i].clone()).collect()));
                    let mut k = n as isize - 1;
                    while k >= 0 {
                        idx[k as usize] += 1;
                        if idx[k as usize] == r.len() {
                            idx[k as usize] = 0;
                            k -= 1;
                        } else {
                            break;
                        }
                    }
                    if k < 0 {
                        break;
                    }
                }
                Ok(out) // odometer order over normalized components is already the normalized order
            }
            SetK::RecSet(names, sets) => {
                let total = self.enum_size("a set of records")?;
                if total == Some(0) {
                    return Ok(vec![]);
                }
                let mut es = Vec::with_capacity(sets.len());
                for s in sets {
                    es.push(s.elems()?);
                }
                let mut out = Vec::with_capacity(total.unwrap_or(0));
                if es.iter().any(|e| e.is_empty()) {
                    return Ok(out);
                }
                let n = es.len();
                let mut idx = vec![0usize; n];
                loop {
                    out.push(Value::Record(Rc::new(RecordV::new(names.clone(), idx.iter().enumerate().map(|(k, &i)| es[k][i].clone()).collect()))));
                    let mut k = n as isize - 1;
                    while k >= 0 {
                        idx[k as usize] += 1;
                        if idx[k as usize] == es[k as usize].len() {
                            idx[k as usize] = 0;
                            k -= 1;
                        } else {
                            break;
                        }
                    }
                    if k < 0 {
                        break;
                    }
                }
                Ok(out) // odometer order over normalized components is already the normalized order
            }
            SetK::Cross(sets) => {
                let total = self.enum_size("a Cartesian product")?;
                if total == Some(0) {
                    return Ok(vec![]);
                }
                let mut es = Vec::with_capacity(sets.len());
                for s in sets {
                    es.push(s.elems()?);
                }
                let mut out = Vec::with_capacity(total.unwrap_or(0));
                if es.iter().any(|e| e.is_empty()) {
                    return Ok(out);
                }
                let n = es.len();
                let mut idx = vec![0usize; n];
                loop {
                    out.push(Value::Tuple(TupleV::rc(idx.iter().enumerate().map(|(k, &i)| es[k][i].clone()).collect())));
                    let mut k = n as isize - 1;
                    while k >= 0 {
                        idx[k as usize] += 1;
                        if idx[k as usize] == es[k as usize].len() {
                            idx[k as usize] = 0;
                            k -= 1;
                        } else {
                            break;
                        }
                    }
                    if k < 0 {
                        break;
                    }
                }
                Ok(out)
            }
            SetK::Seq(base) => {
                if base.is_provably_empty() {
                    return Ok(vec![empty_tuple()]);
                }
                eval_err(format!("Attempted to enumerate the non-enumerable set Seq({}).", fmt_set(base)))
            }
            SetK::Inf(_) => eval_err(format!("Attempted to enumerate the non-enumerable set {}.", fmt_set(self))),
            SetK::KSubset(0, _) => Ok(vec![Value::Set(empty_set())]),
            SetK::KSubset(..) if self.is_provably_empty() => Ok(vec![]),
            SetK::Any | SetK::KSubset(..) => eval_err(format!("Attempted to enumerate a non-enumerable set ({}).", fmt_set(self))),
            SetK::Cup(a, b) => {
                if !(a.enumerable() && b.enumerable()) {
                    return self.not_enum();
                }
                let mut out = a.elems()?.to_vec();
                out.extend_from_slice(b.elems()?);
                sort_dedup(out)
            }
            SetK::Cap(a, b) => {
                if a.is_provably_empty() || b.is_provably_empty() {
                    return Ok(vec![]);
                }
                let (x, y) = if a.enumerable() {
                    (a, b)
                } else if b.enumerable() {
                    (b, a)
                } else {
                    return self.not_enum();
                };
                let mut out = Vec::new();
                for e in x.elems()? {
                    if y.contains(e)? {
                        out.push(e.clone());
                    }
                }
                sort_dedup(out)
            }
            SetK::Diff(a, b) => {
                if a.is_provably_empty() {
                    return Ok(vec![]);
                }
                if !a.enumerable() {
                    return self.not_enum();
                }
                let mut out = Vec::new();
                for e in a.elems()? {
                    if !b.contains(e)? {
                        out.push(e.clone());
                    }
                }
                sort_dedup(out)
            }
            SetK::Union(ss) => {
                if !self.enumerable() {
                    return self.not_enum();
                }
                let mut out = Vec::new();
                for x in ss {
                    out.extend_from_slice(x.elems()?);
                }
                sort_dedup(out)
            }
            SetK::Filter(f) => {
                if f.s.is_provably_empty() || filter_pred_is_false(f) {
                    return Ok(vec![]);
                }
                if !f.s.enumerable() {
                    return self.not_enum();
                }
                sort_dedup(ev().filter_elems(f)?)
            }
        }
    }
    fn not_enum<X>(&self) -> R<X> {
        eval_err(format!("Attempted to enumerate a non-enumerable set ({}).", self.desc()))
    }
    fn desc(&self) -> String {
        match &self.k {
            SetK::Cup(a, b) => format!("{} \\cup {}", fmt_set(a), fmt_set(b)),
            SetK::Cap(a, b) => format!("{} \\cap {}", fmt_set(a), fmt_set(b)),
            SetK::Diff(a, b) => format!("{} \\ {}", fmt_set(a), fmt_set(b)),
            SetK::Filter(f) => format!("{{x \\in {} : ...}}", fmt_set(&f.s)),
            SetK::Union(_) => "UNION ...".to_string(),
            _ => fmt_set(self),
        }
    }
}

fn is_trivially_false(n: N) -> bool {
    match &n.e {
        crate::ast::E::Bool(false) => true,
        crate::ast::E::Op(crate::ast::K::Not, a) if a.len() == 1 => matches!(a[0].e, crate::ast::E::Bool(true)),
        crate::ast::E::Op(crate::ast::K::And, a) => !a.is_empty() && is_trivially_false(&a[0]),
        _ => false,
    }
}
fn filter_pred_is_false(f: &FilterSet) -> bool {
    match &f.node.e {
        crate::ast::E::SetFilter { pred, .. } => is_trivially_false(pred),
        _ => false,
    }
}

// ---- kinds, comparison, equality ----
fn kind_name(v: &Value) -> &'static str {
    match v {
        Value::Bool(_) => "boolean",
        Value::Int(_) => "integer",
        Value::Str(_) => "string",
        Value::Model(_) => "model value",
        Value::Tuple(_) => "tuple",
        Value::Record(_) => "record",
        Value::Fcn(_) => "function",
        Value::Set(_) => "set",
        _ => "operator",
    }
}
#[cold]
fn cmp_fail<X>(a: &Value, b: &Value) -> R<X> {
    eval_err(format!("Attempted to compare the {} {} with the {} {}", kind_name(a), fmt(a), kind_name(b), fmt(b)))
}
#[cold]
fn eq_fail<X>(a: &Value, b: &Value) -> R<X> {
    eval_err(format!("Attempted to check equality of the {} {} with the {} {}", kind_name(a), fmt(a), kind_name(b), fmt(b)))
}


fn model_cmp(m: StrId, o: &Value) -> R<Ordering> {
    if let Value::Model(x) = o {
        if m != *x && any_typed() {
            if let (Some(t1), Some(t2)) = (model_type(m), model_type(*x)) {
                if t1 != t2 {
                    return eval_err(format!("Attempted to compare the differently-typed model values {} and {}", str_of(m), str_of(*x)));
                }
            }
        }
        return Ok(m.0.cmp(&x.0));
    }
    if any_typed() && model_type(m).is_some() {
        return eval_err(format!("Attempted to compare the typed model value {} with the non-model value\n{}", str_of(m), fmt(o)));
    }
    Ok(Ordering::Less) // an untyped model value is smaller than every non-model value
}

/// Total order used for set normalization. Mirrors TLC's compareTo.
pub fn compare(a: &Value, b: &Value) -> R<Ordering> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => Ok(x.cmp(y)),
        (Value::Str(x), Value::Str(y)) => Ok(x.0.cmp(&y.0)),
        (Value::Bool(x), Value::Bool(y)) => Ok(x.cmp(y)),
        (Value::Model(m), _) => model_cmp(*m, b),
        (_, Value::Model(m)) => Ok(model_cmp(*m, a)?.reverse()),
        (Value::Int(_), _) | (Value::Str(_), _) | (Value::Bool(_), _) => cmp_fail(a, b),
        (Value::Set(x), Value::Set(y)) => {
            if let (SetK::Inf(i), SetK::Inf(j)) = (&x.k, &y.k) {
                return Ok((*i as u8).cmp(&(*j as u8)));
            }
            if matches!(x.k, SetK::Inf(_)) || matches!(y.k, SetK::Inf(_)) {
                let (u, o) = if matches!(x.k, SetK::Inf(_)) { (x, y) } else { (y, x) };
                return eval_err(format!("Attempted to compare overridden value {} with non-overridden value:\n{}", fmt_set(u), fmt_set(o)));
            }
            if Rc::ptr_eq(x, y) {
                return Ok(Ordering::Equal);
            }
            // TLC (KSubsetValue.compareTo): non-empty k-subsets of the same infinite base are ordered by k
            if let (SetK::KSubset(k1, b1), SetK::KSubset(k2, b2)) = (&x.k, &y.k) {
                if let (SetK::Inf(i), SetK::Inf(j)) = (&b1.k, &b2.k) {
                    if i == j && *k1 >= 0 && *k2 >= 0 && k1 != k2 {
                        return Ok(k1.cmp(k2));
                    }
                }
            }
            let (x, y) = (x.elems()?, y.elems()?);
            if x.len() != y.len() {
                return Ok(x.len().cmp(&y.len()));
            }
            for i in 0..x.len() {
                let c = compare(&x[i], &y[i])?;
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            Ok(Ordering::Equal)
        }
        (Value::Set(_), _) => cmp_fail(a, b),
        (Value::Tuple(x), Value::Tuple(y)) => {
            if Rc::ptr_eq(x, y) {
                return Ok(Ordering::Equal);
            }
            if x.len() != y.len() {
                return Ok(x.len().cmp(&y.len()));
            }
            for i in 0..x.len() {
                let c = match scalar_cmp(&x[i], &y[i]) {
                    Some(c) => c,
                    None => compare(&x[i], &y[i])?,
                };
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            Ok(Ordering::Equal)
        }
        (Value::Record(x), Value::Record(y)) => {
            if Rc::ptr_eq(x, y) {
                return Ok(Ordering::Equal);
            }
            let n = x.names.len();
            if n != y.names.len() {
                return Ok(n.cmp(&y.names.len()));
            }
            if !Rc::ptr_eq(&x.names, &y.names) {
                for i in 0..n {
                    if x.names[i] != y.names[i] {
                        return Ok(x.names[i].0.cmp(&y.names[i].0));
                    }
                }
            }
            for i in 0..n {
                let c = match scalar_cmp(&x.vals[i], &y.vals[i]) {
                    Some(c) => c,
                    None => compare(&x.vals[i], &y.vals[i])?,
                };
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            Ok(Ordering::Equal)
        }
        (Value::Tuple(_) | Value::Record(_) | Value::Fcn(_), Value::Tuple(_) | Value::Record(_) | Value::Fcn(_)) => fcn_cmp(a, b),
        _ => cmp_fail(a, b),
    }
}

fn fcn_cmp(a: &Value, b: &Value) -> R<Ordering> {
    let (da, db) = (domain_elems(a)?, domain_elems(b)?);
    if da.len() != db.len() {
        return Ok(da.len().cmp(&db.len()));
    }
    let (va, vb) = (fcn_values(a)?, fcn_values(b)?);
    for i in 0..da.len() {
        let c = compare(&da[i], &db[i])?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    for i in 0..da.len() {
        let c = compare(&va[i], &vb[i])?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(Ordering::Equal)
}

fn model_eq(m: StrId, o: &Value) -> R<bool> {
    if let Value::Model(x) = o {
        if m == *x {
            return Ok(true);
        }
        if let (Some(t1), Some(t2)) = (model_type(m), model_type(*x)) {
            if t1 != t2 {
                return eval_err(format!("Attempted to check equality of the differently-typed model values {} and {}", str_of(m), str_of(*x)));
            }
        }
        return Ok(false);
    }
    if model_type(m).is_some() {
        return eval_err(format!("Attempted to check equality of typed model value {} and non-model value\n{}", str_of(m), fmt(o)));
    }
    Ok(false)
}

pub fn val_eq(a: &Value, b: &Value) -> R<bool> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => Ok(x == y),
        (Value::Str(x), Value::Str(y)) => Ok(x == y),
        (Value::Bool(x), Value::Bool(y)) => Ok(x == y),
        (Value::Model(m), _) => model_eq(*m, b),
        (_, Value::Model(m)) => model_eq(*m, a),
        (Value::Int(_) | Value::Str(_) | Value::Bool(_) | Value::Undef, _) => eq_fail(a, b),
        (_, Value::Int(_) | Value::Str(_) | Value::Bool(_) | Value::Undef) => eq_fail(a, b),
        (Value::Set(x), Value::Set(y)) => set_eq(x, y),
        (Value::Set(_), _) => eq_fail(a, b),
        (Value::Tuple(x), Value::Tuple(y)) => {
            if Rc::ptr_eq(x, y) {
                return Ok(true);
            }
            if x.len() != y.len() {
                return Ok(false);
            }
            for i in 0..x.len() {
                if !val_eq(&x[i], &y[i])? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Record(x), Value::Record(y)) => {
            if Rc::ptr_eq(x, y) {
                return Ok(true);
            }
            let n = x.names.len();
            if n != y.names.len() {
                return Ok(false);
            }
            if !Rc::ptr_eq(&x.names, &y.names) && x.names[..] != y.names[..] {
                return Ok(false);
            }
            for i in 0..n {
                if !val_eq(&x.vals[i], &y.vals[i])? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Fcn(x), Value::Fcn(y)) => {
            if Rc::ptr_eq(x, y) {
                return Ok(true);
            }
            let n = x.dom.len();
            if n != y.dom.len() {
                return Ok(false);
            }
            if !Rc::ptr_eq(&x.dom, &y.dom) {
                for i in 0..n {
                    if !val_eq(&x.dom[i], &y.dom[i])? {
                        return Ok(false);
                    }
                }
            }
            for i in 0..n {
                if !val_eq(&x.vals[i], &y.vals[i])? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Tuple(_) | Value::Record(_) | Value::Fcn(_), Value::Tuple(_) | Value::Record(_) | Value::Fcn(_)) => Ok(false), // canonical forms differ
        (Value::Closure(x), Value::Closure(y)) if Rc::ptr_eq(x, y) => Ok(true),
        (Value::DefRef(x), Value::DefRef(y)) if Rc::ptr_eq(x, y) => Ok(true),
        (Value::LazyFcn(x), Value::LazyFcn(y)) if Rc::ptr_eq(x, y) => Ok(true),
        _ => eq_fail(a, b),
    }
}

pub fn set_eq(a: &Rc<SetV>, b: &Rc<SetV>) -> R<bool> {
    if Rc::ptr_eq(a, b) {
        return Ok(true);
    }
    if let (SetK::Interval(l1, h1), SetK::Interval(l2, h2)) = (&a.k, &b.k) {
        let s1 = if h1 < l1 { 0i128 } else { (*h1 as i128) - (*l1 as i128) + 1 };
        let s2 = if h2 < l2 { 0i128 } else { (*h2 as i128) - (*l2 as i128) + 1 };
        return Ok(s1 == s2 && (s1 == 0 || l1 == l2));
    }
    // Avoid materializing huge intervals when comparing against an explicit finite set.
    if let (SetK::Enum(e), SetK::Interval(lo, hi)) | (SetK::Interval(lo, hi), SetK::Enum(e)) = (&a.k, &b.k) {
        let iv_len = if hi < lo { 0i128 } else { (*hi as i128) - (*lo as i128) + 1 };
        if iv_len != e.len() as i128 {
            return Ok(false);
        }
        for (idx, elem) in e.iter().enumerate() {
            if !val_eq(elem, &Value::Int(*lo + idx as i64))? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    // SUBSET A = SUBSET B exactly when A = B: no need to build either (they may be too large to)
    if let (SetK::Subset(x), SetK::Subset(y)) = (&a.k, &b.k) {
        return set_eq(x, y);
    }
    let (ea, eb) = (a.enumerable(), b.enumerable());
    if !ea || !eb {
        if let (SetK::Inf(x), SetK::Inf(y)) = (&a.k, &b.k) {
            return Ok(x == y);
        }
        if let (SetK::Seq(x), SetK::Seq(y)) = (&a.k, &b.k) {
            return set_eq(x, y);
        }
        if let (SetK::FcnSet(d1, r1), SetK::FcnSet(d2, r2)) = (&a.k, &b.k) {
            // Neither side is provably empty (those are enumerable above), so non-empty function sets
            // are equal iff their domains and codomains agree.
            if d1.is_provably_nonempty() && d2.is_provably_nonempty() && r1.is_provably_nonempty() && r2.is_provably_nonempty() {
                return Ok(set_eq(d1, d2)? && set_eq(r1, r2)?);
            }
        }
        if let (SetK::Cross(s1), SetK::Cross(s2)) = (&a.k, &b.k) {
            if s1.iter().all(|x| x.is_provably_nonempty()) && s2.iter().all(|x| x.is_provably_nonempty()) {
                if s1.len() != s2.len() {
                    return Ok(false);
                }
                for (x, y) in s1.iter().zip(s2.iter()) {
                    if !set_eq(x, y)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
        }
        // TLC (KSubsetValue.equals): only compare `k` and base sets after confirming non-emptiness;
        // if either side is empty (or base cardinality < k), both must be empty to be equal.
        if let (SetK::KSubset(k1, b1), SetK::KSubset(k2, b2)) = (&a.k, &b.k) {
            let e1 = a.is_provably_empty();
            let e2 = b.is_provably_empty();
            let ne1 = a.is_provably_nonempty();
            let ne2 = b.is_provably_nonempty();
            if e1 && e2 {
                return Ok(true);
            }
            if (e1 && ne2) || (e2 && ne1) {
                return Ok(false);
            }
            if *k1 == 0 && *k2 == 0 {
                return Ok(true);
            }
            if *k1 > 0 && *k2 > 0 && ne1 && ne2 {
                return Ok(k1 == k2 && set_eq(b1, b2)?);
            }
            if k1 == k2 && matches!(set_eq(b1, b2), Ok(true)) {
                return Ok(true);
            }
        }
        // sets of records over the same fields with equal component sets
        if let (SetK::RecSet(n1, s1), SetK::RecSet(n2, s2)) = (&a.k, &b.k) {
            if s1.iter().all(|x| x.is_provably_nonempty()) && s2.iter().all(|x| x.is_provably_nonempty()) {
                if n1 != n2 {
                    return Ok(false);
                }
                for (x, y) in s1.iter().zip(s2.iter()) {
                    if !set_eq(x, y)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
        }
        if (a.is_provably_infinite() && b.finite()) || (b.is_provably_infinite() && a.finite()) {
            return Ok(false);
        }
        if a.finite() && b.finite() {
            if let (Ok(sa), Ok(sb)) = (a.size(), b.size()) {
                if sa != sb {
                    return Ok(false);
                }
            }
        }
        return eval_err("Attempted to check equality of non-enumerable sets.".into());
    }
    let (x, y) = (a.elems()?, b.elems()?);
    if x.len() != y.len() {
        return Ok(false);
    }
    for i in 0..x.len() {
        if !val_eq(&x[i], &y[i])? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `compare` for two scalars of the same kind, without a call; None for everything else.
#[inline(always)]
pub fn scalar_cmp(a: &Value, b: &Value) -> Option<Ordering> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => Some(x.cmp(y)),
        (Value::Str(x), Value::Str(y)) => Some(x.0.cmp(&y.0)),
        (Value::Bool(x), Value::Bool(y)) => Some(x.cmp(y)),
        (Value::Model(x), Value::Model(y)) if !any_typed() => Some(x.0.cmp(&y.0)),
        _ => None,
    }
}

pub fn bsearch(arr: &[Value], v: &Value) -> R<Option<usize>> {
    let (mut lo, mut hi) = (0isize, arr.len() as isize - 1);
    while lo <= hi {
        let mid = (lo + hi) >> 1;
        let c = match scalar_cmp(&arr[mid as usize], v) {
            Some(c) => c,
            None => compare(&arr[mid as usize], v)?,
        };
        match c {
            Ordering::Equal => return Ok(Some(mid as usize)),
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid - 1,
        }
    }
    Ok(None)
}

/// Stable sort with a fallible comparator: the first comparison error is reported.
pub fn try_sort_by<T>(a: &mut [T], mut f: impl FnMut(&T, &T) -> R<Ordering>) -> R<()> {
    let mut error: Option<Box<Fail>> = None;
    a.sort_by(|x, y| {
        if error.is_some() {
            return Ordering::Equal;
        }
        match f(x, y) {
            Ok(o) => o,
            Err(e) => {
                error = Some(e);
                Ordering::Equal
            }
        }
    });
    match error {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

pub fn sort_dedup(mut a: Vec<Value>) -> R<Vec<Value>> {
    if a.len() < 2 {
        return Ok(a);
    }
    let mut sorted = true;
    for i in 1..a.len() {
        if compare(&a[i - 1], &a[i])? != Ordering::Less {
            sorted = false;
            break;
        }
    }
    if sorted {
        return Ok(a);
    }
    try_sort_by(&mut a, compare)?;
    let mut out: Vec<Value> = Vec::with_capacity(a.len());
    for v in a {
        if let Some(last) = out.last() {
            if compare(last, &v)? == Ordering::Equal {
                continue;
            }
        }
        out.push(v);
    }
    Ok(out)
}
pub fn mk_set(elems: Vec<Value>) -> R<Value> {
    Ok(SetV::of(sort_dedup(elems)?))
}

// ---- functions ----
/// The canonical shape of a function with a given (sorted, duplicate-free) domain.
pub enum FcnShape {
    Empty,
    Tuple,
    Record(Rc<Vec<StrId>>),
    Fcn(Rc<Vec<Value>>),
}
impl FcnShape {
    pub fn of(dom: &[Value]) -> FcnShape {
        let n = dom.len();
        if n == 0 {
            return FcnShape::Empty;
        }
        match &dom[0] {
            Value::Int(1) => {
                if dom.iter().enumerate().all(|(i, d)| matches!(d, Value::Int(x) if *x == i as i64 + 1)) {
                    return FcnShape::Tuple;
                }
            }
            Value::Str(_) => {
                if dom.iter().all(|d| matches!(d, Value::Str(_))) {
                    return FcnShape::Record(Rc::new(dom.iter().map(|d| if let Value::Str(s) = d { *s } else { unreachable!() }).collect()));
                }
            }
            _ => {}
        }
        FcnShape::Fcn(Rc::new(dom.to_vec()))
    }
    /// As `of`, taking the domain: a function that is neither a tuple nor a record keeps the vector.
    pub fn of_owned(dom: Vec<Value>) -> FcnShape {
        match dom.first() {
            None => FcnShape::Empty,
            Some(Value::Int(1)) | Some(Value::Str(_)) => match FcnShape::of(&dom) {
                FcnShape::Fcn(_) => FcnShape::Fcn(Rc::new(dom)),
                sh => sh,
            },
            _ => FcnShape::Fcn(Rc::new(dom)),
        }
    }
    pub fn make(&self, vals: Vec<Value>) -> Value {
        match self {
            FcnShape::Empty => empty_tuple(),
            FcnShape::Tuple => Value::Tuple(TupleV::rc(vals)),
            FcnShape::Record(names) => Value::Record(Rc::new(RecordV::new(names.clone(), vals))),
            FcnShape::Fcn(dom) => Value::Fcn(Rc::new(FcnV::new(dom.clone(), vals))),
        }
    }
}
/// Build a function from a sorted, deduplicated domain and parallel values, in canonical form.
pub fn make_fcn(dom: &[Value], vals: Vec<Value>) -> Value {
    FcnShape::of(dom).make(vals)
}
/// As `make_fcn`, for a domain the caller no longer needs.
pub fn make_fcn_owned(dom: Vec<Value>, vals: Vec<Value>) -> Value {
    FcnShape::of_owned(dom).make(vals)
}
/// Build from unsorted pairs (the first of equal keys wins).
pub fn make_fcn_from_pairs(mut pairs: Vec<(Value, Value)>) -> R<Value> {
    // already strictly increasing (the usual case: pairs derived from a sorted domain): nothing to sort
    let mut sorted = true;
    for i in 1..pairs.len() {
        let c = match scalar_cmp(&pairs[i - 1].0, &pairs[i].0) {
            Some(c) => c,
            None => compare(&pairs[i - 1].0, &pairs[i].0).unwrap_or(Ordering::Equal), // a failure is reported by the sort
        };
        if c != Ordering::Less {
            sorted = false;
            break;
        }
    }
    if sorted {
        let (dom, vals): (Vec<Value>, Vec<Value>) = pairs.into_iter().unzip();
        return Ok(make_fcn_owned(dom, vals));
    }
    try_sort_by(&mut pairs, |x, y| compare(&x.0, &y.0))?;
    let mut dom: Vec<Value> = Vec::with_capacity(pairs.len());
    let mut vals: Vec<Value> = Vec::with_capacity(pairs.len());
    for (d, v) in pairs {
        if let Some(last) = dom.last() {
            if compare(last, &d)? == Ordering::Equal {
                continue;
            }
        }
        dom.push(d);
        vals.push(v);
    }
    Ok(make_fcn(&dom, vals))
}
pub fn make_record(names: &[StrId], vals: Vec<Value>) -> Value {
    let mut idx: Vec<usize> = (0..names.len()).collect();
    idx.sort_by_key(|&i| names[i].0);
    let mut slots: Vec<Option<Value>> = vals.into_iter().map(Some).collect();
    Value::Record(Rc::new(RecordV::new(Rc::new(idx.iter().map(|&i| names[i]).collect()), idx.iter().map(|&i| slots[i].take().unwrap()).collect())))
}
pub fn is_fcn(v: &Value) -> bool {
    matches!(v, Value::Tuple(_) | Value::Record(_) | Value::Fcn(_))
}
pub fn domain_elems(f: &Value) -> R<std::borrow::Cow<'_, [Value]>> {
    use std::borrow::Cow;
    match f {
        Value::Tuple(t) => Ok(Cow::Owned((1..=t.len() as i64).map(Value::Int).collect())),
        Value::Record(r) => Ok(Cow::Owned(r.names.iter().map(|n| Value::Str(*n)).collect())),
        Value::Fcn(f) => Ok(Cow::Borrowed(&f.dom[..])),
        _ => eval_err(format!("Attempted to compute the domain of the non-function value:\n{}", fmt(f))),
    }
}
pub fn domain_of(f: &Value) -> Option<Rc<SetV>> {
    match f {
        Value::Tuple(t) => Some(Rc::new(SetV::new(SetK::Interval(1, t.len() as i64)))),
        Value::Record(r) => Some(Rc::new(SetV::new(SetK::Enum(r.names.iter().map(|n| Value::Str(*n)).collect())))),
        Value::Fcn(f) => Some(Rc::new(SetV::new(SetK::Enum(f.dom.to_vec())))),
        _ => None,
    }
}
pub fn fcn_values(f: &Value) -> R<&[Value]> {
    match f {
        Value::Tuple(t) => Ok(t),
        Value::Record(r) => Ok(&r.vals),
        Value::Fcn(f) => Ok(&f.vals),
        _ => eval_err(format!("Attempted to apply a function operation to the non-function value:\n{}", fmt(f))),
    }
}

// ---- hashing ----
/// 128-bit content-addressed word / state fingerprint composed of two independent 64-bit
/// additive lanes (`lo`, `hi`). Equal values (as decided by `val_eq`) always hash identically
/// because every value is hashed in its canonical form.
#[repr(C)]
#[derive(Copy, Clone, PartialEq, Eq, Default, Debug, Hash)]
pub struct Word128 {
    pub lo: u64,
    pub hi: u64,
}
impl Word128 {
    pub const ZERO: Word128 = Word128 { lo: 0, hi: 0 };
    #[inline(always)]
    pub const fn new(lo: u64, hi: u64) -> Word128 {
        Word128 { lo, hi }
    }
    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        self.lo == 0 && self.hi == 0
    }
    #[inline(always)]
    pub const fn wrapping_add(self, rhs: Word128) -> Word128 {
        Word128 {
            lo: self.lo.wrapping_add(rhs.lo),
            hi: self.hi.wrapping_add(rhs.hi),
        }
    }
    #[inline(always)]
    pub const fn wrapping_sub(self, rhs: Word128) -> Word128 {
        Word128 {
            lo: self.lo.wrapping_sub(rhs.lo),
            hi: self.hi.wrapping_sub(rhs.hi),
        }
    }
}

/// 64-bit fingerprint hasher (folded-multiply mixing). Equal values (as decided by `val_eq`) hash equally
/// because every value is hashed in its canonical form.
pub struct Hasher {
    h: u64,
}
const K1: u64 = 0x9E37_79B9_7F4A_7C15;
const K2: u64 = 0xD6E8_FEB8_6659_FD93;
impl Hasher {
    pub fn new() -> Hasher {
        Hasher { h: 0x243F_6A88_85A3_08D3 }
    }
    #[inline]
    pub fn add(&mut self, x: u64) {
        let m = ((self.h ^ x) as u128).wrapping_mul(K2 as u128);
        self.h = ((m as u64) ^ ((m >> 64) as u64)).wrapping_add(K1);
    }
    /// Composite values are hashed once: the result is cached in the value and mixed into the enclosing
    /// hash (unchanged parts of a state are shared between states, so most of a state is never re-hashed).
    #[inline]
    pub fn value(&mut self, v: &Value) -> R<()> {
        let w = value_word128(v)?;
        self.add(w.lo);
        self.add(w.hi);
        Ok(())
    }
    #[inline]
    pub fn finish(&self) -> u64 {
        let mut h = self.h;
        h ^= h >> 32;
        h = h.wrapping_mul(0xD6E8_FEB8_6659_FD93);
        h ^= h >> 32;
        h = h.wrapping_mul(0xD6E8_FEB8_6659_FD93);
        h ^= h >> 32;
        h
    }
}
// The 128-bit words of composite values are component-wise sums (mod 2^64 x 2^64) of one
// 128-bit non-linearly mixed term per element, so that the word of a value changed in a few
// places is the old word with those terms replaced (`stepcache::delta_word`):
// - a function (tuple, record or function, whichever its domain makes it: the word does not depend on
//   which) is `fn_tag128(n)` plus `entry_term128(word of k, word of f[k])` for each k in its domain;
// - a set is `set_tag128(n)` plus `elem_term128(word of e)` for each element e.
#[inline]
fn mix_word(mut x: u64) -> u64 {
    // SplitMix64 / Stafford Mix13 bijective avalanche mixer.
    x ^= x >> 30;
    x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}
#[inline]
fn mix_word2(mut x: u64) -> u64 {
    // Independent bijective avalanche mixer (MoreMur) with distinct shifts and multipliers.
    x ^= x >> 27;
    x = x.wrapping_mul(0x3C79_AC49_2BA7_B653);
    x ^= x >> 33;
    x = x.wrapping_mul(0x1C69_B3F7_4AC4_AE35);
    x ^ (x >> 27)
}
#[inline]
fn mix_word3(mut x: u64) -> u64 {
    // Third independent bijective avalanche mixer (Stafford Mix04) for the second 64-bit lane.
    x ^= x >> 33;
    x = x.wrapping_mul(0x62A9_D9ED_7997_05F5);
    x ^= x >> 28;
    x = x.wrapping_mul(0xCB24_D0A5_C88C_35B3);
    x ^ (x >> 32)
}
/// The folded 128-bit product of `a` and `b`.
#[inline]
fn mum(a: u64, b: u64) -> u64 {
    let m = (a as u128).wrapping_mul(b as u128);
    (m as u64) ^ ((m >> 64) as u64)
}
/// Full 128-bit -> 128-bit cross-lane non-linear avalanche mixer.
#[inline]
fn mix128(lo: u64, hi: u64, c_lo: u64, c_hi: u64) -> Word128 {
    let a = mix_word(lo ^ c_lo);
    let b = mix_word2(hi ^ c_hi);
    let p0 = mum(a ^ b.rotate_left(19), b ^ 0x9E37_79B9_7F4A_7C15);
    let p1 = mum(b ^ a.rotate_right(29), a ^ 0xD6E8_FEB8_6659_FD93);
    Word128 {
        lo: mix_word3(p0 ^ b.rotate_left(37)),
        hi: mix_word2(p1 ^ a.rotate_right(23)),
    }
}
/// Secondary content-based 64-bit string hash (independent from `intern::str_hash`), cached per
/// global `StrId` so strings have full 128-bit content identity across all threads.
const PROVISIONAL_STR_ID: u32 = 0x4000_0000;
thread_local! {
    static STR_HASH2_TABLE: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(Vec::new()) };
    static STR_HASH2_PTR: Cell<(*const u64, usize)> = const { Cell::new((std::ptr::null(), 0)) };
}
fn content_hash2(s: &str) -> u64 {
    let b = s.as_bytes();
    let mut h = mix_word3((b.len() as u64) ^ 0x428A_2F98_D728_AE22);
    let mut i = 0;
    while i + 8 <= b.len() {
        let chunk = u64::from_le_bytes(b[i..i + 8].try_into().unwrap());
        h = mix_word2(h.wrapping_add(chunk.wrapping_mul(0xC2B2_AE3D_27D4_EB4F)));
        i += 8;
    }
    if i < b.len() {
        let mut tail = 0u64;
        for (k, &byte) in b[i..].iter().enumerate() {
            tail |= (byte as u64) << (k * 8);
        }
        h = mix_word3(h ^ tail.wrapping_mul(0x1656_67B1_9E37_79F9));
    }
    let out = mix_word2(h ^ 0x7137_4491_23EF_65CD);
    if out == 0 { 1 } else { out }
}
#[inline]
fn str_hash2(id: StrId) -> u64 {
    let (p, len) = STR_HASH2_PTR.with(|c| c.get());
    if (id.0 as usize) < len {
        // SAFETY: table belongs to this thread and pointer/len are refreshed on resize.
        let h = unsafe { *p.add(id.0 as usize) };
        if h != 0 {
            return h;
        }
    }
    str_hash2_slow(id)
}
#[cold]
fn str_hash2_slow(id: StrId) -> u64 {
    let h = content_hash2(&str_of(id));
    if id.0 < PROVISIONAL_STR_ID {
        STR_HASH2_TABLE.with(|t| {
            let mut t = t.borrow_mut();
            let i = id.0 as usize;
            if i >= t.len() {
                t.resize((i + 1).next_power_of_two(), 0);
            }
            t[i] = h;
            STR_HASH2_PTR.with(|c| c.set((t.as_ptr(), t.len())));
        });
    }
    h
}
#[inline]
pub fn fn_tag128(n: usize) -> Word128 {
    Word128 {
        lo: mix_word(0x0F17_C710_9E37_79B8u64.wrapping_add(n as u64)),
        hi: mix_word3(0x8D58_AC26_C710_F170u64.wrapping_add(n as u64)),
    }
}
#[inline]
pub fn set_tag128(n: usize) -> Word128 {
    Word128 {
        lo: mix_word2(0x05E7_5E75_517C_C1B7u64.wrapping_add(n as u64)),
        hi: mix_word3(0xA409_3822_299F_31D0u64.wrapping_add(n as u64)),
    }
}
#[inline]
pub fn fn_tag(n: usize) -> u64 {
    fn_tag128(n).lo
}
#[inline]
pub fn set_tag(n: usize) -> u64 {
    set_tag128(n).lo
}
/// Non-linear, domain-separated 128-bit per-entry term for additive function/tuple/record hashes.
#[inline]
pub fn entry_term128(wk: Word128, wv: Word128) -> Word128 {
    let k0 = mix_word(wk.lo ^ 0xA076_1D64_78BD_642F);
    let k1 = mix_word3(wk.hi ^ 0x2D35_8DCC_AA6C_78A5);
    let v0 = mix_word2(wv.lo ^ 0xE703_7ED1_A0B4_28DB);
    let v1 = mix_word(wv.hi ^ 0x8BB8_4B93_962E_ACC9);
    let lo = mix_word(mum(k0 ^ v1.rotate_left(13), v0 ^ k1.rotate_right(21)) ^ k0.rotate_left(23) ^ v0.rotate_right(17) ^ k1 ^ v1);
    let hi = mix_word2(mum(k1 ^ v0.rotate_left(31), v1 ^ k0.rotate_right(11)) ^ k1.rotate_left(19) ^ v1.rotate_right(29) ^ k0 ^ v0);
    Word128 { lo, hi }
}
/// Non-linear, 128-bit cross-lane per-element term for additive set hashes.
#[inline]
pub fn elem_term128(we: Word128) -> Word128 {
    mix128(we.lo, we.hi, 0x8EBC_6AF0_9C88_C6E3, 0x5899_65CC_7537_4CC3)
}
/// Legacy 64-bit entry term (retained for callers using 64-bit words).
#[inline]
pub fn entry_term(wk: u64, wv: u64) -> u64 {
    let a = mix_word(wk ^ 0xA076_1D64_78BD_642F);
    let b = mix_word2(wv ^ 0xE703_7ED1_A0B4_28DB);
    mix_word(mum(a, b) ^ a.rotate_left(23) ^ b.rotate_right(17))
}
/// Legacy 64-bit element term (retained for callers using 64-bit words).
#[inline]
pub fn elem_term(we: u64) -> u64 {
    let a = mix_word(we ^ 0x8EBC_6AF0_9C88_C6E3);
    mix_word2(a.wrapping_add(0x5899_65CC_7537_4CC3))
}
/// 128-bit words of scalar integers, strings, booleans, and model values.
#[inline]
pub fn int_word128(i: i64) -> Word128 {
    let u = i as u64;
    Word128 {
        lo: mix_word(u ^ 0x2545_F491_4F6C_DD1D),
        hi: mix_word3(u.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x517C_C1B7_2722_0A95),
    }
}
#[inline]
pub fn str_word128(s: StrId) -> Word128 {
    Word128 {
        lo: mix_word2(str_hash(s) ^ 0x5752_94D0_49BB_1331),
        hi: mix_word3(str_hash2(s) ^ 0xB54A_DA94_75B7_12F3),
    }
}
#[inline]
pub fn model_word128(m: StrId) -> Word128 {
    Word128 {
        lo: mix_word2(str_hash(m) ^ 0x4D0D_E1F1_C710_9E37),
        hi: mix_word3(str_hash2(m) ^ 0x3C6E_F372_FE94_F82B),
    }
}
#[inline]
pub fn int_word(i: i64) -> u64 {
    int_word128(i).lo
}
#[inline]
pub fn str_word(s: StrId) -> u64 {
    str_word128(s).lo
}
pub const BOOL_FALSE_WORD128: Word128 = Word128 { lo: 0x6A09_E667_F3BC_C908, hi: 0x3C6E_F372_FE94_F82B };
pub const BOOL_TRUE_WORD128: Word128 = Word128 { lo: 0xBB67_AE85_84CA_A73B, hi: 0xA54F_F53A_5F1D_36F1 };

/// The 128-bit content word that stands for a value in a state fingerprint: a tagged scalar,
/// or the cached 128-bit word of a composite (see `fn_tag128` / `set_tag128`).
#[inline]
pub fn value_word128(v: &Value) -> R<Word128> {
    Ok(match v {
        Value::Int(i) => int_word128(*i),
        Value::Bool(b) => {
            if *b {
                BOOL_TRUE_WORD128
            } else {
                BOOL_FALSE_WORD128
            }
        }
        Value::Str(s) => str_word128(*s),
        Value::Model(m) => model_word128(*m),
        Value::Tuple(t) => {
            let (lo, hi) = (t.h.get(), t.h_hi.get());
            if lo != 0 || hi != 0 {
                Word128 { lo, hi }
            } else {
                composite_word128(v)?
            }
        }
        Value::Record(r) => {
            let (lo, hi) = (r.h.get(), r.h_hi.get());
            if lo != 0 || hi != 0 {
                Word128 { lo, hi }
            } else {
                composite_word128(v)?
            }
        }
        Value::Fcn(f) => {
            let (lo, hi) = (f.h.get(), f.h_hi.get());
            if lo != 0 || hi != 0 {
                Word128 { lo, hi }
            } else {
                composite_word128(v)?
            }
        }
        Value::Set(s) => {
            let (lo, hi) = (s.h.get(), s.h_hi.get());
            if lo != 0 || hi != 0 {
                Word128 { lo, hi }
            } else {
                composite_word128(v)?
            }
        }
        _ => composite_word128(v)?,
    })
}

/// Low 64-bit word of `value_word128(v)` (retained for `hashcons` and 64-bit callers).
#[inline]
pub fn value_word(v: &Value) -> R<u64> {
    Ok(value_word128(v)?.lo)
}

#[inline(never)]
fn composite_word128(v: &Value) -> R<Word128> {
    match v {
        Value::Tuple(t) => {
            let (lo, hi) = (t.h.get(), t.h_hi.get());
            if lo != 0 || hi != 0 {
                return Ok(Word128 { lo, hi });
            }
            let mut w = fn_tag128(t.len());
            for (i, x) in t.iter().enumerate() {
                w = w.wrapping_add(entry_term128(int_word128(i as i64 + 1), value_word128(x)?));
            }
            t.h.set(w.lo);
            t.h_hi.set(w.hi);
            Ok(w)
        }
        Value::Record(r) => {
            let (lo, hi) = (r.h.get(), r.h_hi.get());
            if lo != 0 || hi != 0 {
                return Ok(Word128 { lo, hi });
            }
            let mut w = fn_tag128(r.names.len());
            for i in 0..r.names.len() {
                w = w.wrapping_add(entry_term128(str_word128(r.names[i]), value_word128(&r.vals[i])?));
            }
            r.h.set(w.lo);
            r.h_hi.set(w.hi);
            Ok(w)
        }
        Value::Set(s) => {
            let (lo, hi) = (s.h.get(), s.h_hi.get());
            if lo != 0 || hi != 0 {
                return Ok(Word128 { lo, hi });
            }
            let mut w;
            if let SetK::Interval(lo, hi) = &s.k {
                // the same as the enumerated set, without materializing it
                let n = if hi < lo { 0 } else { ((*hi as i128) - (*lo as i128) + 1) as usize };
                w = set_tag128(n);
                for i in *lo..=*hi {
                    w = w.wrapping_add(elem_term128(int_word128(i)));
                }
            } else {
                let e = s.elems()?;
                w = set_tag128(e.len());
                for x in e {
                    w = w.wrapping_add(elem_term128(value_word128(x)?));
                }
            }
            s.h.set(w.lo);
            s.h_hi.set(w.hi);
            Ok(w)
        }
        Value::Fcn(f) => {
            let (lo, hi) = (f.h.get(), f.h_hi.get());
            if lo != 0 || hi != 0 {
                return Ok(Word128 { lo, hi });
            }
            let mut w = fn_tag128(f.dom.len());
            for i in 0..f.dom.len() {
                w = w.wrapping_add(entry_term128(value_word128(&f.dom[i])?, value_word128(&f.vals[i])?));
            }
            f.h.set(w.lo);
            f.h_hi.set(w.hi);
            Ok(w)
        }
        _ => eval_err("Attempted to fingerprint a non-value (operator or lazy function).".into()),
    }
}

// ---- printing (TLC format) ----
fn fmt_str(s: &str, o: &mut String) {
    o.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => o.push_str("\\\\"),
            '"' => o.push_str("\\\""),
            '\n' => o.push_str("\\n"),
            '\t' => o.push_str("\\t"),
            '\r' => o.push_str("\\r"),
            '\x0c' => o.push_str("\\f"),
            c => o.push(c),
        }
    }
    o.push('"');
}
/// TLC's test for a field name (FcnRcdValue.isName): letters, digits and `_` with at least one letter, and
/// not the start of a fairness operator. A function whose keys are all such strings prints as a record.
fn is_ident(s: &str) -> bool {
    s.chars().all(|c| c.is_alphanumeric() || c == '_')
        && s.chars().any(|c| c.is_alphabetic())
        && !(s.chars().count() > 3 && (s.starts_with("WF_") || s.starts_with("SF_")))
}

thread_local! {
    static FMT_ERR: std::cell::RefCell<Option<Box<Fail>>> = const { std::cell::RefCell::new(None) };
}
/// Like `fmt`, but reports an error raised while enumerating a lazy set that has to be printed
/// (the TypeScript `fmt` throws in that case).
pub fn fmt_checked(v: &Value) -> R<String> {
    FMT_ERR.with(|c| *c.borrow_mut() = None);
    let s = fmt(v);
    match FMT_ERR.with(|c| c.borrow_mut().take()) {
        Some(e) => Err(e),
        None => Ok(s),
    }
}

pub fn fmt(v: &Value) -> String {
    let mut o = String::new();
    fmt_into(v, &mut o);
    o
}
pub fn fmt_set(s: &SetV) -> String {
    let mut o = String::new();
    fmt_set_into(s, &mut o);
    o
}
fn join(items: &[Value], sep: &str, o: &mut String) {
    for (i, x) in items.iter().enumerate() {
        if i > 0 {
            o.push_str(sep);
        }
        fmt_into(x, o);
    }
}
fn fmt_set_into(s: &SetV, o: &mut String) {
    match &s.k {
        SetK::Enum(e) => {
            o.push('{');
            join(e, ", ", o);
            o.push('}');
        }
        SetK::Interval(lo, hi) => {
            o.push_str(&format!("{}..{}", lo, hi));
        }
        SetK::Subset(b) => {
            o.push_str("SUBSET ");
            fmt_set_into(b, o);
        }
        SetK::FcnSet(d, r) => {
            o.push('[');
            fmt_set_into(d, o);
            o.push_str(" -> ");
            fmt_set_into(r, o);
            o.push(']');
        }
        SetK::RecSet(names, sets) => {
            o.push('[');
            for i in 0..names.len() {
                if i > 0 {
                    o.push_str(", ");
                }
                o.push_str(&str_of(names[i]));
                o.push_str(": ");
                fmt_set_into(&sets[i], o);
            }
            o.push(']');
        }
        SetK::Cross(sets) => {
            o.push('(');
            for (i, x) in sets.iter().enumerate() {
                if i > 0 {
                    o.push_str(" \\X ");
                }
                fmt_set_into(x, o);
            }
            o.push(')');
        }
        SetK::Seq(b) => {
            o.push_str("Seq(");
            fmt_set_into(b, o);
            o.push(')');
        }
        SetK::Inf(k) => o.push_str(match k {
            Inf::Nat => "Nat",
            Inf::Int => "Int",
            Inf::Real => "Real",
            Inf::String => "STRING",
        }),
        SetK::Any => o.push_str("Any"),
        SetK::KSubset(0, _) => o.push_str("{{}}"),
        SetK::KSubset(k, b) => {
            o.push_str(&format!("kSubset({}, ", k));
            fmt_set_into(b, o);
            o.push(')');
        }
        _ => {
            if s.is_derived() && s.enumerable() {
                match s.elems() {
                    Ok(e) => {
                        o.push('{');
                        join(e, ", ", o);
                        o.push('}');
                        return;
                    }
                    Err(e) => FMT_ERR.with(|c| {
                        let mut c = c.borrow_mut();
                        if c.is_none() {
                            *c = Some(e);
                        }
                    }),
                }
            }
            o.push_str(&s.desc());
        }
    }
}
pub fn fmt_into(v: &Value, o: &mut String) {
    match v {
        Value::Undef => o.push_str("<undefined>"),
        Value::Int(i) => o.push_str(&i.to_string()),
        Value::Bool(b) => o.push_str(if *b { "TRUE" } else { "FALSE" }),
        Value::Str(s) => fmt_str(&str_of(*s), o),
        Value::Model(m) => o.push_str(&str_of(*m)),
        Value::Tuple(t) => {
            o.push_str("<<");
            join(t, ", ", o);
            o.push_str(">>");
        }
        Value::Record(r) => {
            // [a |-> 1] only when every key is a name; otherwise ("72" :> 1 @@ ...), as TLC prints it
            let names: Vec<_> = r.names.iter().map(|n| str_of(*n)).collect();
            let rec = names.iter().all(|n| is_ident(n));
            o.push(if rec { '[' } else { '(' });
            for (i, n) in names.iter().enumerate() {
                if i > 0 {
                    o.push_str(if rec { ", " } else { " @@ " });
                }
                if rec {
                    o.push_str(n);
                } else {
                    fmt_str(n, o);
                }
                o.push_str(if rec { " |-> " } else { " :> " });
                fmt_into(&r.vals[i], o);
            }
            o.push(if rec { ']' } else { ')' });
        }
        Value::Fcn(f) => {
            o.push('(');
            for i in 0..f.dom.len() {
                if i > 0 {
                    o.push_str(" @@ ");
                }
                fmt_into(&f.dom[i], o);
                o.push_str(" :> ");
                fmt_into(&f.vals[i], o);
            }
            o.push(')');
        }
        Value::Set(s) => fmt_set_into(s, o),
        Value::Closure(c) => o.push_str(&format!("<operator {}>", c.name)),
        Value::DefRef(d) => o.push_str(&format!("<operator {}>", d.def.name)),
        Value::LazyFcn(_) => o.push_str("<lazy function>"),
        Value::Thunk(_) => o.push_str("<operator>"),
    }
}
