//! Liveness checking (port of liveness.ts): temporal formula normalisation, tableau construction, and
//! SCC search over the product of the state graph and the tableau (same approach as TLC: possible
//! error models made of []<> (AE) and <>[] (EA) constraints plus a particle tableau for the rest).
use crate::ast::*;
use crate::checker::*;
use crate::eval::*;
use crate::intern::*;
use crate::model::*;
use crate::value::{make_record, mk_set, TupleV, Value};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

// ---- live expressions ----
enum LE {
    Bool(bool),
    Atom { id: usize, lvl: u8 },
    Not(L, u8),
    And(Vec<L>, u8),
    Or(Vec<L>, u8),
    Always(L),
    Eventually(L),
}
type L = Rc<LE>;

fn lvl(x: &LE) -> u8 {
    match x {
        LE::Bool(_) => 0,
        LE::Atom { lvl, .. } | LE::Not(_, lvl) | LE::And(_, lvl) | LE::Or(_, lvl) => *lvl,
        LE::Always(_) | LE::Eventually(_) => 3,
    }
}
fn mk_bool(b: bool) -> L {
    Rc::new(LE::Bool(b))
}
fn mk_not(a: &L) -> L {
    match &**a {
        LE::Bool(v) => mk_bool(!v),
        LE::Not(x, _) => x.clone(),
        _ => Rc::new(LE::Not(a.clone(), lvl(a))),
    }
}
fn mk_junc(and: bool, items: Vec<L>) -> L {
    let mut out: Vec<L> = vec![];
    for x in items {
        match &*x {
            LE::Bool(v) => {
                if *v == !and {
                    return x; // TRUE in or / FALSE in and
                }
            }
            LE::And(xs, _) if and => out.extend(xs.iter().cloned()),
            LE::Or(xs, _) if !and => out.extend(xs.iter().cloned()),
            _ => out.push(x),
        }
    }
    if out.is_empty() {
        return mk_bool(and);
    }
    if out.len() == 1 {
        return out.pop().unwrap();
    }
    let l = out.iter().map(|x| lvl(x)).max().unwrap();
    Rc::new(if and { LE::And(out, l) } else { LE::Or(out, l) })
}

#[derive(Clone)]
enum AtomKind {
    Expr(N),
    /// <<A>>_v built from WF_v(A) / SF_v(A)
    Angle(N, N),
    EnabledAngle(N, N),
}
#[derive(Clone)]
struct Atom {
    kind: AtomKind,
    ctx: C,
}

struct Pem {
    ae_state: Vec<L>,
    ae_action: Vec<L>,
    ea: Vec<L>,
}
struct Group {
    tf: L,
    pems: Vec<Pem>,
}

struct Part {
    preds: Vec<L>,
    succ: Vec<usize>,
    // insertion-ordered sets (JS Set semantics): the order decides the numbering of particles
    set: Vec<usize>,
    next: Vec<usize>,
}
struct Tableau {
    init: Vec<usize>,
    parts: Vec<Part>,
    promises: Vec<(usize, usize)>, // (eventually formula, its body)
}

fn config_err<T>(msg: String) -> R<T> {
    err("config", msg)
}

pub struct Liveness<'a, 'b> {
    model: &'a Model,
    checker: &'b Checker<'a>,
    atom_ids: HashMap<(usize, usize), usize>,
    atoms: Vec<Atom>,
    /// TLC does not fold constants through temporal operators when it decides whether a property is a
    /// tautology ([]TRUE stays a temporal formula); switched off for that test only.
    fold_temporal: bool,
    // graph
    s: usize,
    e_start: Vec<u32>,
    e_to: Vec<u32>,
    e_act: Vec<i32>,
    e_state: Option<Vec<Option<StateRef>>>,
    /// values of the state-level and the action-level atoms, by atom id, then by state or edge number:
    /// 0 = not evaluated, 1 = false, 2 = true; an atom never evaluated has an empty table
    state_cache: Vec<Vec<u8>>,
    edge_cache: Vec<Vec<u8>>,
    compiled_preds: Vec<Option<crate::compile::LivePred>>,
    compiled_acts: Vec<Option<crate::compile::LiveAct>>,
    compiled_angles: Vec<Option<crate::compile::LiveAngle>>,
    bp_preds: Vec<Option<crate::bitpack::BpLivePred>>,
    bp_enabled: Vec<Option<crate::bitpack::BpLiveEnabled>>,
    bp_angles: Vec<Option<crate::bitpack::BpLiveAngle>>,
    enabled_nxt: std::cell::RefCell<Option<StateRef>>,
    groups: Option<Vec<Group>>,
    uses_trace: bool,
    var_names: Vec<Name>,
    pub tautology: bool,
}

struct LevelGuard {
    ev: &'static Evaluator,
    prev: i64,
}
impl LevelGuard {
    fn enter(ev: &'static Evaluator) -> Self {
        let prev = ev.stats.level.get();
        LevelGuard { ev, prev }
    }
}
impl Drop for LevelGuard {
    fn drop(&mut self) {
        self.ev.stats.level.set(self.prev);
    }
}

impl<'a, 'b> Liveness<'a, 'b> {
    pub fn new(model: &'a Model, checker: &'b Checker<'a>) -> Self {
        Liveness {
            model,
            checker,
            atom_ids: HashMap::new(),
            atoms: vec![],
            fold_temporal: true,
            s: 0,
            e_start: vec![],
            e_to: vec![],
            e_act: vec![],
            e_state: None,
            state_cache: vec![],
            edge_cache: vec![],
            compiled_preds: vec![],
            compiled_acts: vec![],
            compiled_angles: vec![],
            bp_preds: vec![],
            bp_enabled: vec![],
            bp_angles: vec![],
            enabled_nxt: std::cell::RefCell::new(None),
            groups: None,
            uses_trace: false,
            var_names: vec![],
            tautology: false,
        }
    }

    fn bind_trace_for_state(&self, s: usize) {
        if !self.uses_trace {
            return;
        }
        let steps = if s < self.checker.parent.len() {
            self.checker.trace_to(s)
        } else {
            vec![TraceStep { state: self.checker.state_at(s), action: None, id: s as i64 }]
        };
        let lvl = steps.len() as i64;
        let prefix: Vec<Value> = steps.iter().map(|st| crate::stdlib::state_to_record(&self.var_names, &st.state)).collect();
        let st = steps.last().map(|st| st.state.clone()).unwrap_or_else(|| self.checker.state_at(s));
        self.checker.ev.stats.level.set(lvl);
        crate::stdlib::set_trace_prefix(st, prefix);
    }

    fn mk_always(&self, a: L) -> L {
        if matches!(&*a, LE::Bool(_)) && self.fold_temporal { a } else { Rc::new(LE::Always(a)) }
    }
    fn mk_eventually(&self, a: L) -> L {
        if matches!(&*a, LE::Bool(_)) && self.fold_temporal { a } else { Rc::new(LE::Eventually(a)) }
    }

    fn atom(&mut self, e: N, ctx: &C, l: i8) -> L {
        let key = (e as *const Node as usize, ctx.as_ref().map_or(0, |c| Rc::as_ptr(c) as usize));
        let id = match self.atom_ids.get(&key) {
            Some(id) => *id,
            None => {
                let id = self.atoms.len();
                self.atom_ids.insert(key, id);
                self.atoms.push(Atom { kind: AtomKind::Expr(e), ctx: ctx.clone() });
                id
            }
        };
        Rc::new(LE::Atom { id, lvl: (l.max(1)) as u8 })
    }
    fn fresh_atom(&mut self, kind: AtomKind, ctx: &C, l: u8) -> L {
        let id = self.atoms.len();
        self.atoms.push(Atom { kind, ctx: ctx.clone() });
        Rc::new(LE::Atom { id, lvl: l })
    }

    fn const_eval(&self, e: N, ctx: &C) -> Option<bool> {
        let ev = self.model.ev;
        ev.set_state(&StateData::blank(0), None);
        ev.init_mode.set(false);
        let prev_touch = ev.st_touch.get();
        match ev.eval(e, ctx) {
            Ok(Value::Bool(b)) if ev.st_touch.get() == prev_touch => Some(b),
            _ => None,
        }
    }

    fn to_live(&mut self, e: N, ctx: &C) -> R<L> {
        check_stack()?;
        let ev = self.model.ev;
        let l = expr_level(ev, e, ctx);
        if l == 0 {
            if let Some(v) = self.const_eval(e, ctx) {
                return Ok(mk_bool(v));
            }
            return Ok(self.atom(e, ctx, 1));
        }
        if l <= 2 {
            return Ok(self.atom(e, ctx, l));
        }
        match &e.e {
            E::App { .. } => {
                if let Some((b, c)) = ev.expand_app(e, ctx)? {
                    return self.to_live(b, &c);
                }
            }
            E::Let { defs, body, .. } => return self.to_live(body, &ev.bind_let(defs, ctx)),
            E::Quant { forall, bounds, body } => {
                let mut ctxs: Vec<C> = vec![];
                ev.set_state(&StateData::blank(0), None);
                ev.for_bindings(bounds, ctx, &mut |c| {
                    ctxs.push(c.clone());
                    Ok(false)
                })?;
                let mut parts = vec![];
                for c in &ctxs {
                    parts.push(self.to_live(body, c)?);
                }
                return Ok(mk_junc(*forall, parts));
            }
            E::Op(k, a) => match k {
                K::And | K::Or => {
                    let mut parts = vec![];
                    for x in a {
                        parts.push(self.to_live(x, ctx)?);
                    }
                    return Ok(mk_junc(*k == K::And, parts));
                }
                K::Not => return Ok(mk_not(&self.to_live(&a[0], ctx)?)),
                K::Imp => {
                    let x = mk_not(&self.to_live(&a[0], ctx)?);
                    let y = self.to_live(&a[1], ctx)?;
                    return Ok(mk_junc(false, vec![x, y]));
                }
                K::Eqv => {
                    let (x, y) = (self.to_live(&a[0], ctx)?, self.to_live(&a[1], ctx)?);
                    return Ok(mk_junc(false, vec![mk_junc(true, vec![x.clone(), y.clone()]), mk_junc(true, vec![mk_not(&x), mk_not(&y)])]));
                }
                K::If => {
                    if expr_level(ev, &a[0], ctx) == 0 {
                        // constant guard: translate only the chosen branch (lets recursive temporal operators terminate)
                        if let Some(gv) = self.const_eval(&a[0], ctx) {
                            return self.to_live(if gv { &a[1] } else { &a[2] }, ctx);
                        }
                    }
                    let g = self.to_live(&a[0], ctx)?;
                    let t = self.to_live(&a[1], ctx)?;
                    let f = self.to_live(&a[2], ctx)?;
                    return Ok(mk_junc(false, vec![mk_junc(true, vec![g.clone(), t]), mk_junc(true, vec![mk_not(&g), f])]));
                }
                K::Always => {
                    let x = self.to_live(&a[0], ctx)?;
                    return Ok(self.mk_always(x));
                }
                K::Eventually => {
                    let x = self.to_live(&a[0], ctx)?;
                    return Ok(self.mk_eventually(x));
                }
                K::LeadsTo => {
                    let x = mk_not(&self.to_live(&a[0], ctx)?);
                    let y = self.to_live(&a[1], ctx)?;
                    let y = self.mk_eventually(y);
                    return Ok(self.mk_always(mk_junc(false, vec![x, y])));
                }
                K::Wf | K::Sf => {
                    let en = self.fresh_atom(AtomKind::EnabledAngle(&a[1], &a[0]), ctx, 1);
                    let act = self.fresh_atom(AtomKind::Angle(&a[1], &a[0]), ctx, 2);
                    if *k == K::Wf {
                        let x = self.mk_eventually(mk_junc(false, vec![mk_not(&en), act]));
                        return Ok(self.mk_always(x));
                    }
                    let x = self.mk_always(mk_not(&en));
                    let x = self.mk_eventually(x);
                    let y = self.mk_eventually(act);
                    let y = self.mk_always(y);
                    return Ok(mk_junc(false, vec![x, y]));
                }
                _ => {}
            },
            _ => {}
        }
        config_err(format!(
            "TLC cannot handle the temporal formula at line {}, col {} to line {}, col {} of module {}",
            e.loc[0],
            e.loc[1],
            e.loc[2],
            e.loc[3],
            e.module_str().unwrap_or_else(|| "?".into())
        ))
    }

    // Push negations inward; non-temporal subtrees stay as (possibly negated) predicates.
    fn push_neg(&self, x: &L, neg: bool) -> L {
        if lvl(x) <= 2 {
            return if neg { mk_not(x) } else { x.clone() };
        }
        match &**x {
            LE::Not(a, _) => self.push_neg(a, !neg),
            LE::And(xs, _) | LE::Or(xs, _) => {
                let is_and = matches!(&**x, LE::And(..));
                mk_junc(is_and != neg, xs.iter().map(|y| self.push_neg(y, neg)).collect())
            }
            LE::Always(a) => {
                if neg {
                    self.mk_eventually(self.push_neg(a, true))
                } else {
                    self.mk_always(self.push_neg(a, false))
                }
            }
            LE::Eventually(a) => {
                if neg {
                    self.mk_always(self.push_neg(a, true))
                } else {
                    self.mk_eventually(self.push_neg(a, false))
                }
            }
            _ => x.clone(),
        }
    }

    fn simp(&self, x: &L) -> L {
        if lvl(x) <= 2 {
            return x.clone();
        }
        match &**x {
            // As TLC does: []<>p \/ []<>q is []<>(p \/ q), and <>[]p /\ <>[]q is <>[](p /\ q). Without this a
            // conjunction of n fairness conditions written as disjunctions has 2^n disjuncts in its normal form.
            LE::And(xs, _) | LE::Or(xs, _) => {
                let and = matches!(&**x, LE::And(..));
                let (mut rest, mut bodies) = (vec![], vec![]);
                for y in xs {
                    let y = self.simp(y);
                    let body = match &*y {
                        LE::Eventually(a) if and => match &**a {
                            LE::Always(b) if lvl(b) <= 2 => Some(b.clone()),
                            _ => None,
                        },
                        LE::Always(a) if !and => match &**a {
                            LE::Eventually(b) if lvl(b) <= 2 => Some(b.clone()),
                            _ => None,
                        },
                        _ => None,
                    };
                    match body {
                        Some(b) => bodies.push(b),
                        None => rest.push(y),
                    }
                }
                if !bodies.is_empty() {
                    let b = mk_junc(and, bodies);
                    rest.push(if and { self.mk_eventually(self.mk_always(b)) } else { self.mk_always(self.mk_eventually(b)) });
                }
                mk_junc(and, rest)
            }
            LE::Always(a0) => {
                let a = self.simp(a0);
                match &*a {
                    LE::Always(_) => return a,
                    LE::And(ys, 3) => return mk_junc(true, ys.iter().map(|y| self.simp(&self.mk_always(y.clone()))).collect()),
                    LE::Eventually(b) => match &**b {
                        LE::Always(_) => return a, // []<>[]p = <>[]p
                        LE::Or(ys, 3) => return mk_junc(false, ys.iter().map(|y| self.simp(&self.mk_always(self.mk_eventually(y.clone())))).collect()),
                        _ => {}
                    },
                    _ => {}
                }
                self.mk_always(a)
            }
            LE::Eventually(a0) => {
                let a = self.simp(a0);
                match &*a {
                    LE::Eventually(_) => return a,
                    LE::Or(ys, 3) => return mk_junc(false, ys.iter().map(|y| self.simp(&self.mk_eventually(y.clone()))).collect()),
                    LE::Always(b) => match &**b {
                        LE::Eventually(_) => return a, // <>[]<>p = []<>p
                        LE::And(ys, 3) => return mk_junc(true, ys.iter().map(|y| self.simp(&self.mk_eventually(self.mk_always(y.clone())))).collect()),
                        _ => {}
                    },
                    _ => {}
                }
                self.mk_eventually(a)
            }
            _ => x.clone(),
        }
    }

    fn dnf(&self, x: &L) -> R<Vec<Vec<L>>> {
        match &**x {
            LE::Or(xs, 3) => {
                let mut out = vec![];
                for y in xs {
                    out.extend(self.dnf(y)?);
                }
                Ok(out)
            }
            LE::And(xs, 3) => {
                let mut acc: Vec<Vec<L>> = vec![vec![]];
                for y in xs {
                    let d = self.dnf(y)?;
                    let mut next = Vec::with_capacity(acc.len() * d.len());
                    for a in &acc {
                        for b in &d {
                            let mut v = a.clone();
                            v.extend(b.iter().cloned());
                            next.push(v);
                        }
                    }
                    acc = next;
                    if acc.len() > 100000 {
                        return config_err("The temporal formula is too large to check (DNF blow-up).".into());
                    }
                }
                Ok(acc)
            }
            LE::Bool(v) => Ok(if *v { vec![vec![]] } else { vec![] }),
            _ => Ok(vec![vec![x.clone()]]),
        }
    }

    fn key(&self, x: &LE) -> String {
        match x {
            LE::Bool(v) => (if *v { "T" } else { "F" }).to_string(),
            LE::Atom { id, .. } => format!("a{}", id),
            LE::Not(a, _) => format!("!{}", self.key(a)),
            LE::Always(a) => format!("[]{}", self.key(a)),
            LE::Eventually(a) => format!("<>{}", self.key(a)),
            LE::And(xs, _) => format!("&({})", xs.iter().map(|y| self.key(y)).collect::<Vec<_>>().join(",")),
            LE::Or(xs, _) => format!("|({})", xs.iter().map(|y| self.key(y)).collect::<Vec<_>>().join(",")),
        }
    }

    // ---- graph ----
    /// The graph of the states `0..limit`: their recorded successors and a stuttering step each. With
    /// `limit` below the number of states it is the partial graph of a periodic check: the states the
    /// search has expanded. An edge to a state outside is kept in the arrays, so that edge numbers stay
    /// the same from one check to the next and the graph is only ever extended (`graph_from` on), and
    /// is skipped when the graph is walked (`check_group`), as TLC skips a node that is not "done"
    /// (LiveWorker.checkSccs).
    fn build_graph(&mut self, limit: usize) {
        let c = self.checker;
        let s_count = limit;
        let from = self.s.min(s_count);
        self.s = s_count;
        let mut e_count = s_count - from;
        for i in from..s_count {
            e_count += c.succ[i].len();
        }
        let with_states = c.succ_state.is_some();
        let mut e_state: Vec<Option<StateRef>> = self.e_state.take().unwrap_or_default();
        self.e_start.truncate(from);
        self.e_start.reserve(s_count + 1 - from);
        self.e_to.reserve(e_count);
        self.e_act.reserve(e_count);
        for i in from..s_count {
            self.e_start.push(self.e_to.len() as u32);
            let (su, sa) = (&c.succ[i], &c.succ_act[i]);
            let mut seen: Vec<u32> = Vec::with_capacity(su.len());
            let real = c.succ_state.as_ref().map(|ss| &ss[i]);
            for j in 0..su.len() {
                if real.is_none() && seen.contains(&su[j]) {
                    continue;
                }
                seen.push(su[j]);
                if let Some(r) = real {
                    e_state.push(Some(r[j].clone()));
                }
                self.e_to.push(su[j]);
                self.e_act.push(sa[j] as i32);
            }
            if !seen.contains(&(i as u32)) || real.is_some() {
                // stuttering self-loop
                if with_states {
                    e_state.push(None);
                }
                self.e_to.push(i as u32);
                self.e_act.push(-1);
            }
        }
        self.e_start.push(self.e_to.len() as u32);
        if with_states {
            self.e_state = Some(e_state);
        }
        // what earlier checks evaluated stays valid: a state or an edge keeps its number
        let e_count = self.e_to.len();
        self.state_cache.resize(self.atoms.len(), vec![]);
        self.edge_cache.resize(self.atoms.len(), vec![]);
        for v in self.state_cache.iter_mut().filter(|v| !v.is_empty()) {
            v.resize(s_count, 0);
        }
        for v in self.edge_cache.iter_mut().filter(|v| !v.is_empty()) {
            v.resize(e_count, 0);
        }
    }

    fn compile_atoms(&mut self) {
        let nv = self.model.vars.len();
        self.compiled_preds.clear();
        self.compiled_acts.clear();
        self.compiled_angles.clear();
        self.bp_preds.clear();
        self.bp_enabled.clear();
        self.bp_angles.clear();
        let pg = self.checker.packed_graph.as_ref();
        let mut any_generic_enabled = false;
        for a in &self.atoms {
            match &a.kind {
                AtomKind::Expr(e) => {
                    let bp = pg.and_then(|g| g.compile_live_pred(self.model, e, &a.ctx));
                    let generic = if bp.is_none() { crate::compile::compile_live_pred(e, &a.ctx, nv) } else { None };
                    self.bp_preds.push(bp);
                    self.bp_enabled.push(None);
                    self.bp_angles.push(None);
                    self.compiled_preds.push(generic);
                    self.compiled_acts.push(None);
                    self.compiled_angles.push(None);
                }
                AtomKind::EnabledAngle(act, v) => {
                    let bp = if base_of(&a.ctx).is_none() {
                        pg.and_then(|g| g.compile_live_enabled(self.model, act, v, &a.ctx))
                    } else {
                        None
                    };
                    let plan = if bp.is_none() && base_of(&a.ctx).is_none() {
                        any_generic_enabled = true;
                        crate::compile::compile_live_act(act, &a.ctx, nv)
                    } else {
                        None
                    };
                    self.bp_preds.push(None);
                    self.bp_enabled.push(bp);
                    self.bp_angles.push(None);
                    self.compiled_preds.push(None);
                    self.compiled_acts.push(plan);
                    self.compiled_angles.push(None);
                }
                AtomKind::Angle(act, v) => {
                    let bp = if base_of(&a.ctx).is_none() {
                        pg.and_then(|g| g.compile_live_angle(self.model, act, v, &a.ctx))
                    } else {
                        None
                    };
                    let plan = if bp.is_none() && base_of(&a.ctx).is_none() {
                        crate::compile::compile_live_angle(act, v, &a.ctx, nv)
                    } else {
                        None
                    };
                    self.bp_preds.push(None);
                    self.bp_enabled.push(None);
                    self.bp_angles.push(bp);
                    self.compiled_preds.push(None);
                    self.compiled_acts.push(None);
                    self.compiled_angles.push(plan);
                }
            }
        }
        if any_generic_enabled {
            *self.enabled_nxt.borrow_mut() = Some(StateData::blank(nv));
        }
    }

    fn eval_atom(&self, id: usize, s: &StateRef, t: Option<&StateRef>) -> R<bool> {
        let a = &self.atoms[id];
        let c = self.checker;
        match &a.kind {
            AtomKind::Expr(e) => {
                if t.is_none() {
                    if let Some(plan) = self.compiled_preds.get(id).and_then(|x| x.as_ref()) {
                        self.prime(s, None);
                        if let Some(b) = plan.eval(c.ev, s) {
                            return Ok(b);
                        }
                    }
                }
                c.eval_pred_at(e, &a.ctx, s, t)
            }
            AtomKind::Angle(act, v) => {
                if let (Some(plan), Some(nxt)) = (self.compiled_angles.get(id).and_then(|x| x.as_ref()), t) {
                    self.prime(s, Some(nxt));
                    if let Some(b) = plan.eval(c.ev, s, nxt) {
                        return Ok(b);
                    }
                }
                // prepare the evaluator exactly as for a predicate, then evaluate <<A>>_v
                self.prime(s, t);
                c.ev.eval_angle(act, v, &a.ctx)
            }
            AtomKind::EnabledAngle(act, v) => {
                if let Some(plan) = self.compiled_acts.get(id).and_then(|x| x.as_ref()) {
                    let nv = self.model.vars.len();
                    let nxt = match self.enabled_nxt.borrow_mut().take() {
                        Some(b) if Rc::strong_count(&b) == 1 => {
                            for i in 0..nv {
                                b.clear(i);
                            }
                            b
                        }
                        _ => StateData::blank(nv),
                    };
                    let ev = c.ev;
                    ev.set_state(s, Some(&nxt));
                    ev.init_mode.set(false);
                    ev.prime_depth.set(0);
                    ev.call_depth.set(0);
                    ev.n_assigned.set(-1_000_000_000);
                    ev.in_enabled.set(ev.in_enabled.get() + 1);
                    let r = plan.run_enabled(ev, s, &nxt, &mut || {
                        if !ev.unchanged_val(v, &a.ctx)? {
                            return Err(Box::new(Fail::Found));
                        }
                        Ok(())
                    });
                    ev.in_enabled.set(ev.in_enabled.get() - 1);
                    ev.set_state(s, None);
                    if Rc::strong_count(&nxt) == 1 {
                        *self.enabled_nxt.borrow_mut() = Some(nxt);
                    }
                    match r {
                        Ok(()) => return Ok(false),
                        Err(e) if matches!(*e, Fail::Found) => return Ok(true),
                        Err(_) => {} // fall back to tree-walker for exact error semantics
                    }
                }
                self.prime(s, t);
                c.ev.enabled_angle(act, v, &a.ctx)
            }
        }
    }
    fn prime(&self, s: &StateRef, t: Option<&StateRef>) {
        let ev = self.checker.ev;
        ev.set_state(s, t);
        ev.init_mode.set(false);
        ev.prime_depth.set(0);
        ev.call_depth.set(0);
        ev.n_assigned.set(0);
    }

    // Evaluate a non-temporal live expression at a state (and, for action level, along edge `e`).
    fn eval_le(&mut self, x: &LE, s: usize, e: i64) -> R<bool> {
        match x {
            LE::Bool(v) => Ok(*v),
            LE::Not(a, _) => Ok(!self.eval_le(a, s, e)?),
            LE::And(xs, _) => {
                for y in xs {
                    if !self.eval_le(y, s, e)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            LE::Or(xs, _) => {
                for y in xs {
                    if self.eval_le(y, s, e)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            LE::Atom { id, lvl } => {
                let id = *id;
                let c = self.checker;
                if *lvl <= 1 {
                    if self.state_cache[id].is_empty() {
                        self.state_cache[id] = vec![0; self.s];
                    }
                    let hit = self.state_cache[id][s];
                    if hit != 0 {
                        return Ok(hit == 2);
                    }
                    if let Some(pg) = c.packed_graph.as_ref() {
                        if let Some(bp) = self.bp_preds.get(id).and_then(|x| x.as_ref()) {
                            if let Some(v) = bp.eval(pg, s) {
                                self.state_cache[id][s] = if v { 2 } else { 1 };
                                return Ok(v);
                            }
                        } else if let Some(bp) = self.bp_enabled.get(id).and_then(|x| x.as_ref()) {
                            if let Some(v) = bp.eval(pg, s) {
                                self.state_cache[id][s] = if v { 2 } else { 1 };
                                return Ok(v);
                            }
                        }
                    }
                    self.bind_trace_for_state(s);
                    let v = self.eval_atom(id, &c.state_at(s), None)?;
                    self.state_cache[id][s] = if v { 2 } else { 1 };
                    return Ok(v);
                }
                if e < 0 {
                    return config_err("TLC cannot handle a temporal formula with an action in a state-level position.".into());
                }
                let e = e as usize;
                if self.edge_cache[id].is_empty() {
                    self.edge_cache[id] = vec![0; self.e_to.len()];
                }
                let hit = self.edge_cache[id][e];
                if hit != 0 {
                    return Ok(hit == 2);
                }
                if self.e_state.is_none() {
                    if let (Some(pg), Some(bp)) = (c.packed_graph.as_ref(), self.bp_angles.get(id).and_then(|x| x.as_ref())) {
                        let t_idx = self.e_to[e] as usize;
                        if let Some(v) = bp.eval(pg, s, t_idx) {
                            self.edge_cache[id][e] = if v { 2 } else { 1 };
                            return Ok(v);
                        }
                    }
                }
                let next = match self.e_state.as_ref().and_then(|es| es[e].clone()) {
                    Some(t) => t,
                    None => c.state_at(self.e_to[e] as usize),
                };
                self.bind_trace_for_state(s);
                let v = self.eval_atom(id, &c.state_at(s), Some(&next))?;
                self.edge_cache[id][e] = if v { 2 } else { 1 };
                Ok(v)
            }
            _ => err("error", "temporal operator in evalLE".into()),
        }
    }

    fn has_action(&self, x: &LE) -> bool {
        match x {
            LE::Atom { lvl, .. } => *lvl == 2,
            LE::Not(a, _) | LE::Always(a) | LE::Eventually(a) => self.has_action(a),
            LE::And(xs, _) | LE::Or(xs, _) => xs.iter().any(|y| self.has_action(y)),
            LE::Bool(_) => false,
        }
    }

    fn whole_formula(&mut self) -> R<L> {
        let m = self.model;
        let mut fair = vec![];
        for f in &m.fairness {
            fair.push(self.to_live(f.e, &f.ctx)?);
        }
        let fair = mk_junc(true, fair);
        let mut props = vec![];
        for p in &m.live_props {
            props.push(self.to_live(p.e, &p.ctx)?);
        }
        Ok(mk_junc(true, vec![fair, mk_junc(false, props.iter().map(mk_not).collect())]))
    }

    /// Normalise the temporal formulas; returns the number of tableau branches (0 = nothing to check).
    pub fn prepare(&mut self) -> R<usize> {
        let mut groups: Vec<Group> = vec![];
        let mut index: HashMap<String, usize> = HashMap::new();
        if self.model.live_props.is_empty() {
            self.groups = Some(groups);
            return Ok(0);
        }
        self.groups = Some(vec![]);
        let formula = self.whole_formula()?;
        let nf = self.simp(&self.push_neg(&formula, false));
        let disjuncts = self.dnf(&nf)?;
        for d in disjuncts {
            let mut pem = Pem { ae_state: vec![], ae_action: vec![], ea: vec![] };
            let mut tfs: Vec<L> = vec![];
            for c in d {
                let mut handled = false;
                match &*c {
                    LE::Always(a) => {
                        if let LE::Eventually(b) = &**a {
                            if lvl(b) <= 2 {
                                if lvl(b) <= 1 {
                                    pem.ae_state.push(b.clone());
                                } else {
                                    pem.ae_action.push(b.clone());
                                }
                                handled = true;
                            }
                        }
                    }
                    LE::Eventually(a) => {
                        if let LE::Always(b) = &**a {
                            if lvl(b) <= 2 {
                                pem.ea.push(b.clone());
                                handled = true;
                            }
                        }
                    }
                    _ => {}
                }
                if !handled {
                    if self.has_action(&c) {
                        return config_err("TLC cannot handle the temporal formula: an action appears outside of a []<> or <>[] context.".into());
                    }
                    tfs.push(c);
                }
            }
            let tf = mk_junc(true, tfs);
            let k = self.key(&tf);
            let gi = *index.entry(k).or_insert_with(|| {
                groups.push(Group { tf: tf.clone(), pems: vec![] });
                groups.len() - 1
            });
            groups[gi].pems.push(pem);
        }
        if groups.is_empty() {
            self.fold_temporal = false;
            let f2 = self.whole_formula();
            self.fold_temporal = true;
            self.tautology = matches!(&*f2?, LE::Bool(false));
        }
        let n = groups.len();
        self.groups = Some(groups);
        Ok(n)
    }

    // ---- tableau ----
    fn build_tableau(&self, tf: &L) -> R<Tableau> {
        #[derive(PartialEq, Clone, Copy)]
        enum Kind {
            Pred,
            And,
            Or,
            Always,
            Eventually,
        }
        struct Form {
            le: L,
            kind: Kind,
            kids: Vec<usize>,
        }
        struct Interner<'x, 'a, 'b> {
            ids: HashMap<String, usize>,
            forms: Vec<Form>,
            lv: &'x Liveness<'a, 'b>,
        }
        impl Interner<'_, '_, '_> {
            fn intern(&mut self, x: &L) -> usize {
                let k = self.lv.key(x);
                if let Some(id) = self.ids.get(&k) {
                    return *id;
                }
                let id = self.forms.len();
                self.ids.insert(k, id);
                self.forms.push(Form { le: x.clone(), kind: Kind::Pred, kids: vec![] });
                if lvl(x) == 3 {
                    match &**x {
                        LE::And(xs, _) | LE::Or(xs, _) => {
                            let kids: Vec<usize> = xs.iter().map(|y| self.intern(y)).collect();
                            self.forms[id].kind = if matches!(&**x, LE::And(..)) { Kind::And } else { Kind::Or };
                            self.forms[id].kids = kids;
                        }
                        LE::Always(a) | LE::Eventually(a) => {
                            let kid = self.intern(a);
                            self.forms[id].kind = if matches!(&**x, LE::Always(_)) { Kind::Always } else { Kind::Eventually };
                            self.forms[id].kids = vec![kid];
                        }
                        _ => {}
                    }
                }
                id
            }
        }
        let mut it = Interner { ids: HashMap::new(), forms: vec![], lv: self };
        let root = it.intern(tf);
        let forms = it.forms;
        let mut promises = vec![];
        for (i, f) in forms.iter().enumerate() {
            if f.kind == Kind::Eventually {
                promises.push((i, f.kids[0]));
            }
        }
        // particles: closed sets of formula ids plus the set of formulas required in the next state
        type P = (Vec<usize>, Vec<usize>);
        fn plus(v: &[usize], f: usize) -> Vec<usize> {
            let mut o = v.to_vec();
            if !o.contains(&f) {
                o.push(f);
            }
            o
        }
        fn rec(forms: &[Form], todo: &[usize], set: Vec<usize>, next: Vec<usize>, out: &mut Vec<P>) {
            let f = match todo.last() {
                None => {
                    out.push((set, next));
                    return;
                }
                Some(f) => *f,
            };
            let rest = &todo[..todo.len() - 1];
            if set.contains(&f) {
                rec(forms, rest, set, next, out);
                return;
            }
            let s2 = plus(&set, f);
            let ff = &forms[f];
            let with = |extra: &[usize]| -> Vec<usize> {
                let mut v = rest.to_vec();
                v.extend_from_slice(extra);
                v
            };
            match ff.kind {
                Kind::Pred => rec(forms, rest, s2, next, out),
                Kind::And => rec(forms, &with(&ff.kids), s2, next, out),
                Kind::Or => {
                    for k in &ff.kids {
                        rec(forms, &with(&[*k]), s2.clone(), next.clone(), out);
                    }
                }
                Kind::Always => {
                    let n2 = plus(&next, f);
                    rec(forms, &with(&[ff.kids[0]]), s2, n2, out);
                }
                Kind::Eventually => {
                    rec(forms, &with(&[ff.kids[0]]), s2.clone(), next.clone(), out);
                    let n2 = plus(&next, f);
                    rec(forms, rest, s2, n2, out);
                }
            }
        }
        let cover = |start: &[usize]| -> Vec<P> {
            let mut out = vec![];
            rec(&forms, start, Vec::new(), Vec::new(), &mut out);
            out
        };
        let mut part_ids: HashMap<P, usize> = HashMap::new();
        let mut parts: Vec<Part> = vec![];
        let mut add = |p: P, parts: &mut Vec<Part>| -> usize {
            let mut key = p.clone();
            key.0.sort_unstable();
            key.1.sort_unstable();
            if let Some(id) = part_ids.get(&key) {
                return *id;
            }
            let id = parts.len();
            let preds = p.0.iter().filter(|f| forms[**f].kind == Kind::Pred).map(|f| forms[*f].le.clone()).collect();
            parts.push(Part { preds, succ: vec![], set: p.0, next: p.1 });
            part_ids.insert(key, id);
            id
        };
        let dedup = |v: Vec<usize>| -> Vec<usize> {
            let mut out: Vec<usize> = vec![];
            for x in v {
                if !out.contains(&x) {
                    out.push(x);
                }
            }
            out
        };
        // the todo list is consumed from its end, so the start list is given in insertion order
        let init = dedup(cover(&[root]).into_iter().map(|p| add(p, &mut parts)).collect());
        let mut i = 0;
        while i < parts.len() {
            let start: Vec<usize> = parts[i].next.clone();
            let succ = dedup(cover(&start).into_iter().map(|p| add(p, &mut parts)).collect());
            parts[i].succ = succ;
            if parts.len() > 20000 {
                return config_err("The temporal formula is too large to check (tableau blow-up).".into());
            }
            i += 1;
        }
        Ok(Tableau { init, parts, promises })
    }

    fn check_group(&mut self, tf: &L, pems: &[Pem]) -> R<Option<CheckResult>> {
        let c = self.checker;
        let tb = self.build_tableau(tf)?;
        let p_count = tb.parts.len();
        let s_count = self.s;
        // product nodes: reachable (state, particle) pairs
        // a table when it is small next to the graph, a map for a large tableau
        let dense = p_count <= 8;
        let mut node_tab: Vec<u32> = if dense { vec![u32::MAX; s_count * p_count] } else { vec![] };
        let mut node_id: HashMap<u64, u32> = HashMap::new();
        let mut n_state: Vec<u32> = vec![];
        let mut n_part: Vec<u32> = vec![];
        let mut adj = Adj::default();
        let mut cons_cache: Vec<u8> = vec![0; s_count * p_count];
        macro_rules! cons {
            ($s:expr, $p:expr) => {{
                let k = $s * p_count + $p;
                if cons_cache[k] == 0 {
                    let mut ok = true;
                    for pr in &tb.parts[$p].preds {
                        if !self.eval_le(pr, $s, -1)? {
                            ok = false;
                            break;
                        }
                    }
                    cons_cache[k] = if ok { 2 } else { 1 };
                }
                cons_cache[k] == 2
            }};
        }
        macro_rules! get_node {
            ($s:expr, $p:expr) => {{
                let k = $s * p_count + $p;
                let known = if dense { node_tab[k] } else { node_id.get(&(k as u64)).copied().unwrap_or(u32::MAX) };
                if known != u32::MAX {
                    known
                } else {
                    let id = n_state.len() as u32;
                    if dense {
                        node_tab[k] = id;
                    } else {
                        node_id.insert(k as u64, id);
                    }
                    n_state.push($s as u32);
                    n_part.push($p as u32);
                    id
                }
            }};
        }
        let mut init_nodes: Vec<u32> = vec![];
        for &s in &c.inits {
            if s as usize >= s_count {
                continue;
            }
            for &p in &tb.init {
                if cons!(s as usize, p) {
                    init_nodes.push(get_node!(s as usize, p));
                }
            }
        }
        let mut n = 0;
        while n < n_state.len() {
            let (s, p) = (n_state[n] as usize, n_part[n] as usize);
            adj.start.push(adj.to.len());
            for e in self.e_start[s]..self.e_start[s + 1] {
                let t = self.e_to[e as usize] as usize;
                if t >= s_count {
                    continue; // partial graph: a state that has not been expanded yet
                }
                for &q in &tb.parts[p].succ {
                    if !cons!(t, q) {
                        continue;
                    }
                    let id = get_node!(t, q);
                    adj.to.push(id);
                    adj.edge.push(e);
                }
            }
            n += 1;
        }
        adj.start.push(adj.to.len());
        drop(node_tab);
        drop(node_id);
        let n_count = n_state.len();
        // group PEMs by their EA constraints
        let mut by_ea: Vec<(String, Vec<usize>)> = vec![];
        for (pi, pem) in pems.iter().enumerate() {
            let mut ks: Vec<String> = pem.ea.iter().map(|x| self.key(x)).collect();
            ks.sort();
            let k = ks.join(";");
            match by_ea.iter_mut().find(|g| g.0 == k) {
                Some(g) => g.1.push(pi),
                None => by_ea.push((k, vec![pi])),
            }
        }
        for (_, pem_ids) in &by_ea {
            let ea: &[L] = &pems[pem_ids[0]].ea;
            // iterative Tarjan
            let mut index: Vec<i32> = vec![-1; n_count];
            let mut low: Vec<i32> = vec![0; n_count];
            let mut on_stack: Vec<bool> = vec![false; n_count];
            let mut comp: Vec<i32> = vec![-1; n_count];
            let mut stack: Vec<u32> = vec![];
            let (mut idx, mut ncomp) = (0i32, 0i32);
            let mut call_n: Vec<u32> = vec![];
            let mut call_j: Vec<usize> = vec![];
            for root in 0..n_count {
                if index[root] != -1 {
                    continue;
                }
                call_n.push(root as u32);
                call_j.push(0);
                index[root] = idx;
                low[root] = idx;
                idx += 1;
                stack.push(root as u32);
                on_stack[root] = true;
                while let Some(&nn) = call_n.last() {
                    let n = nn as usize;
                    let mut j = *call_j.last().unwrap();
                    let mut pushed = false;
                    while j < adj.len(n) {
                        let w = adj.to(n, j) as usize;
                        if !self.edge_ok(ea, &n_state, &adj, n, j)? {
                            j += 1;
                            continue;
                        }
                        if index[w] == -1 {
                            *call_j.last_mut().unwrap() = j + 1;
                            index[w] = idx;
                            low[w] = idx;
                            idx += 1;
                            stack.push(w as u32);
                            on_stack[w] = true;
                            call_n.push(w as u32);
                            call_j.push(0);
                            pushed = true;
                            break;
                        }
                        if on_stack[w] && index[w] < low[n] {
                            low[n] = index[w];
                        }
                        j += 1;
                    }
                    if pushed {
                        continue;
                    }
                    call_n.pop();
                    call_j.pop();
                    if let Some(&par) = call_n.last() {
                        if low[n] < low[par as usize] {
                            low[par as usize] = low[n];
                        }
                    }
                    if low[n] == index[n] {
                        let mut members: Vec<u32> = vec![];
                        loop {
                            let w = stack.pop().unwrap();
                            on_stack[w as usize] = false;
                            comp[w as usize] = ncomp;
                            members.push(w);
                            if w as usize == n {
                                break;
                            }
                        }
                        let g = Graph { comp: &comp, cid: ncomp, n_state: &n_state, n_part: &n_part, adj: &adj, init_nodes: &init_nodes, ea };
                        let r = self.check_component(&members, pems, pem_ids, &tb, &g)?;
                        ncomp += 1;
                        if r.is_some() {
                            return Ok(r);
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    fn edge_ok(&mut self, ea: &[L], n_state: &[u32], adj: &Adj, n: usize, j: usize) -> R<bool> {
        for x in ea {
            if !self.eval_le(x, n_state[n] as usize, adj.edge(n, j) as i64)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn check_component(&mut self, members: &[u32], pems: &[Pem], pem_ids: &[usize], tb: &Tableau, g: &Graph) -> R<Option<CheckResult>> {
        // must contain at least one internal edge
        let mut has_edge = false;
        'outer: for &n in members {
            let n = n as usize;
            for j in 0..g.adj.len(n) {
                if g.comp[g.adj.to(n, j) as usize] == g.cid && self.edge_ok(g.ea, g.n_state, g.adj, n, j)? {
                    has_edge = true;
                    break 'outer;
                }
            }
        }
        if !has_edge {
            return Ok(None);
        }
        // promises
        let mut promise_nodes: Vec<u32> = vec![];
        for (pev, pbody) in &tb.promises {
            let mut found: Option<u32> = None;
            for &n in members {
                let set = &tb.parts[g.n_part[n as usize] as usize].set;
                if !set.contains(pev) || set.contains(pbody) {
                    found = Some(n);
                    break;
                }
            }
            match found {
                None => return Ok(None),
                Some(n) => promise_nodes.push(n),
            }
        }
        for &pi in pem_ids {
            let pem = &pems[pi];
            let mut targets: Vec<(u32, i64)> = promise_nodes.iter().map(|n| (*n, -1)).collect();
            let mut ok = true;
            for x in &pem.ae_state {
                let mut found: Option<u32> = None;
                for &n in members {
                    if self.eval_le(x, g.n_state[n as usize] as usize, -1)? {
                        found = Some(n);
                        break;
                    }
                }
                match found {
                    None => {
                        ok = false;
                        break;
                    }
                    Some(n) => targets.push((n, -1)),
                }
            }
            if !ok {
                continue;
            }
            for x in &pem.ae_action {
                let mut found: Option<(u32, i64)> = None;
                'find: for &n in members {
                    let nu = n as usize;
                    for j in 0..g.adj.len(nu) {
                        if g.comp[g.adj.to(nu, j) as usize] == g.cid
                            && self.edge_ok(g.ea, g.n_state, g.adj, nu, j)?
                            && self.eval_le(x, g.n_state[nu] as usize, g.adj.edge(nu, j) as i64)?
                        {
                            found = Some((n, j as i64));
                            break 'find;
                        }
                    }
                }
                match found {
                    None => {
                        ok = false;
                        break;
                    }
                    Some(t) => targets.push(t),
                }
            }
            if !ok {
                continue;
            }
            return Ok(Some(self.counterexample(&targets, g)?));
        }
        Ok(None)
    }

    // BFS helper: shortest path from `from` to a node satisfying `goal`; `inside` restricts to the component.
    fn bfs(&mut self, g: &Graph, from: &[u32], goal: &dyn Fn(u32) -> bool, inside: bool, min_len: usize) -> R<Option<(Vec<u32>, Vec<u32>)>> {
        let n_count = g.n_state.len();
        let mut prev: Vec<i64> = vec![-2; n_count];
        let mut prev_e: Vec<i64> = vec![-1; n_count];
        let mut q: Vec<u32> = vec![];
        if min_len == 0 {
            for &f in from {
                if prev[f as usize] == -2 {
                    prev[f as usize] = -1;
                    q.push(f);
                }
            }
        } else {
            // paths of length >= 1: seed with successors
            for &f in from {
                let fu = f as usize;
                for j in 0..g.adj.len(fu) {
                    let w = g.adj.to(fu, j) as usize;
                    if inside && (g.comp[w] != g.cid || !self.edge_ok(g.ea, g.n_state, g.adj, fu, j)?) {
                        continue;
                    }
                    if prev[w] == -2 {
                        prev[w] = -3 - f as i64;
                        prev_e[w] = g.adj.edge(fu, j) as i64;
                        q.push(w as u32);
                    }
                }
            }
        }
        let mut h = 0;
        while h < q.len() {
            let n = q[h];
            h += 1;
            if goal(n) {
                let mut nodes: Vec<u32> = vec![];
                let mut edges: Vec<u32> = vec![];
                let mut x = n;
                loop {
                    nodes.push(x);
                    let p = prev[x as usize];
                    if p == -1 {
                        break;
                    }
                    edges.push(prev_e[x as usize] as u32);
                    if p <= -3 {
                        nodes.push((-3 - p) as u32);
                        break;
                    }
                    x = p as u32;
                }
                nodes.reverse();
                edges.reverse();
                return Ok(Some((nodes, edges)));
            }
            let nu = n as usize;
            for j in 0..g.adj.len(nu) {
                let w = g.adj.to(nu, j) as usize;
                if inside && (g.comp[w] != g.cid || !self.edge_ok(g.ea, g.n_state, g.adj, nu, j)?) {
                    continue;
                }
                if prev[w] == -2 {
                    prev[w] = n as i64;
                    prev_e[w] = g.adj.edge(nu, j) as i64;
                    q.push(w as u32);
                }
            }
        }
        Ok(None)
    }

    fn counterexample(&mut self, targets: &[(u32, i64)], g: &Graph) -> R<CheckResult> {
        let c = self.checker;
        let internal = || err::<(Vec<u32>, Vec<u32>)>("error", "internal error: no path while building a liveness counterexample".into());
        let comp = g.comp;
        let cid = g.cid;
        let (pre_nodes, pre_edges) = match self.bfs(g, g.init_nodes, &|n| comp[n as usize] == cid, false, 0)? {
            Some(p) => p,
            None => internal()?,
        };
        let entry = *pre_nodes.last().unwrap();
        // cycle through all targets and back to entry
        let mut cyc_nodes: Vec<u32> = vec![entry];
        let mut cyc_edges: Vec<u32> = vec![];
        let mut cur = entry;
        for &(tn, te) in targets {
            if cur != tn {
                let (pn, pe) = match self.bfs(g, &[cur], &|n| n == tn, true, 0)? {
                    Some(p) => p,
                    None => internal()?,
                };
                cyc_nodes.extend_from_slice(&pn[1..]);
                cyc_edges.extend_from_slice(&pe);
                cur = tn;
            }
            if te >= 0 {
                let w = g.adj.to(cur as usize, te as usize);
                cyc_nodes.push(w);
                cyc_edges.push(g.adj.edge(cur as usize, te as usize));
                cur = w;
            }
        }
        if cur != entry || cyc_edges.is_empty() {
            let (pn, pe) = match self.bfs(g, &[cur], &|n| n == entry, true, if cur == entry { 1 } else { 0 })? {
                Some(p) => p,
                None => internal()?,
            };
            cyc_nodes.extend_from_slice(&pn[1..]);
            cyc_edges.extend_from_slice(&pe);
        }
        // project onto states
        let act_of = |e: u32| -> Option<usize> {
            let a = self.e_act[e as usize];
            if a >= 0 { Some(a as usize) } else { None }
        };
        let mut steps: Vec<TraceStep> = vec![];
        let mut last: i64 = -1;
        for (i, &n) in pre_nodes.iter().enumerate() {
            let s = g.n_state[n as usize] as i64;
            if s == last {
                continue;
            }
            steps.push(TraceStep { state: c.state_at(s as usize), action: if i == 0 { None } else { act_of(pre_edges[i - 1]) }, id: s });
            last = s;
        }
        let loop_start = steps.len() - 1;
        let mut loop_action: Option<usize> = None;
        let mut have_loop_action = false;
        for i in 1..cyc_nodes.len() {
            let s = g.n_state[cyc_nodes[i] as usize] as i64;
            if s == last {
                continue;
            }
            if i == cyc_nodes.len() - 1 {
                // returns to the entry state
                loop_action = act_of(cyc_edges[i - 1]);
                have_loop_action = loop_action.is_some();
                break;
            }
            steps.push(TraceStep { state: c.state_at(s as usize), action: act_of(cyc_edges[i - 1]), id: s });
            last = s;
        }
        if !have_loop_action && steps.len() - 1 > loop_start && steps[steps.len() - 1].id == steps[loop_start].id {
            loop_action = steps.pop().unwrap().action;
            have_loop_action = loop_action.is_some();
        }
        let stutter = steps.len() - 1 == loop_start && !have_loop_action;
        let names: Vec<&String> = self.model.live_props.iter().map(|p| &p.name).collect();
        let mut r = c.result("liveness");
        r.name = if names.len() == 1 { Some(names[0].clone()) } else { None };
        r.trace = Some(steps);
        r.loop_to = Some(if stutter { -1 } else { loop_start as i64 });
        r.loop_action = loop_action;
        Ok(r)
    }
}

/// The edges of the product graph: those of node `n` are `start[n]..start[n + 1]` in `to` (the node
/// reached) and `edge` (the edge of the state graph it comes from).
#[derive(Default)]
struct Adj {
    start: Vec<usize>,
    to: Vec<u32>,
    edge: Vec<u32>,
}
impl Adj {
    #[inline]
    fn len(&self, n: usize) -> usize {
        self.start[n + 1] - self.start[n]
    }
    #[inline]
    fn to(&self, n: usize, j: usize) -> u32 {
        self.to[self.start[n] + j]
    }
    #[inline]
    fn edge(&self, n: usize, j: usize) -> u32 {
        self.edge[self.start[n] + j]
    }
}

struct Graph<'g> {
    comp: &'g [i32],
    cid: i32,
    n_state: &'g [u32],
    n_part: &'g [u32],
    adj: &'g Adj,
    init_nodes: &'g [u32],
    ea: &'g [L],
}

pub(crate) fn describe(e: &Fail) -> String {
    match e {
        Fail::Tla(t) => t.msg.clone(),
        Fail::Check { message, .. } => message.clone(),
        Fail::Found => String::new(),
    }
}

// ---- Periodic liveness checking (TLC's -lncheck) ----
//
// What TLC does (tlc2/tool/ModelChecker.java doPeriodicWork, AbstractChecker.runTLC, liveness/LiveCheck.java
// doLiveCheck / check / check0 / finalCheck, TLCGlobals.lnCheck):
//
// - The main thread waits 3 s after the workers start, then calls doPeriodicWork once every
//   progressInterval (60 s). With `-lncheck default` (any value but final, seqfinal, off) that stops
//   the workers and checks the temporal properties on the graph recorded so far, when (a) the graph has
//   grown by more than 10 % since the last check (livenessThreshold) and (b) liveness checking has used
//   less than 20 % of the run time so far (livenessRatio). Nodes of states that are not expanded yet
//   are "undone" and skipped. A violation ends the run with the counterexample and exit status 13.
// - It prints "Checking temporal properties for the current state space with N total distinct states"
//   (N = the nodes of the graphs, i.e. expanded states times branches) and "Finished checking temporal
//   properties in ...". The check at the end says "complete" instead and follows a progress line.
// - `-lncheck final` / `seqfinal`: only the check at the end. `-lncheck off`: no check at all.
//
// Both of TLC's conditions for *when* are wall-clock time: a run shorter than 3 s never has a periodic
// check, and which states the graph holds at a check depends on the speed of the machine. So TLC's
// output and counterexample under the default are not reproducible, and neither are its state counts
// when it finds a violation early. everystate replaces the clock by the size of the graph, which is
// what the clock stands for:
//
// - the first check runs when 65536 states have been expanded (`LNCHECK_FIRST`). TLC's first check, 3 s
//   after its start, saw between 700 and 320,000 expanded states on the models compared (104,000 on
//   test/liveness/LnShallow); 65536 is within that range, and above the size of every model with a
//   liveness violation in the recorded corpora, whose results therefore stay those of TLC's complete
//   run,
// - the next ones each time the number of expanded states has grown by the factor `LNCHECK_GROWTH`.
//   That subsumes TLC's 10 % rule, and a geometric schedule is the deterministic form of its 20 %
//   budget: the periodic checks before a given one walk at most 1/(GROWTH-1) of its graph, and a check
//   repeats only the graph work of the one before, not the evaluation of predicates (`Kept`). Measured
//   in ARCHITECTURE.md, "Liveness checking".
//
// A check runs between two expansions, at exactly that count, in the one-thread search and in the merge
// of the parallel search alike, so the verdict, the counts, the counterexample and the output are a
// function of the model alone: the same on every machine, every run and with any number of workers. A
// model with fewer than 65536 states behaves as it did before (and as TLC does when it needs less than
// 3 s). `EVERYSTATE_LNCHECK_FIRST` moves the first check (test hook).
//
// Soundness of a partial check: the graph is a subgraph of the complete one (expanded states, their
// recorded steps, stuttering), predicates and ENABLED are evaluated on the states themselves, so a
// lasso found in it is a behaviour of the specification that satisfies the fairness conditions and
// violates the property. Nothing is concluded from a check that finds none.

// ---- Safety-shaped temporal properties, during the search ----
//
// What TLC does (tlc2/tool/liveness/LiveCheck.java, TableauLiveChecker): it builds the graph of (state,
// tableau node) pairs while the search runs. Worker.run calls addNextState for a state when all its
// successors are generated (also after reporting a deadlock there), with the stuttering step among the
// successors. A pair is explored when its state is expanded ("done"). In the recursive addNextState
// (:869-960), when a tableau successor of the pair is consistent with the state and accepting
// (TBGraphNode.isAccepting: the empty particle, which only leads to itself) and one of the branch's
// possible error models has no []<> or <>[] condition (OrderOfSolution.hasEmptyPEM), the pair ends a
// counterexample: every promise is fulfilled and nothing is left to hold, so the path to it followed by
// stuttering violates the property. printErrorTrace (:796-860) prints "Temporal property ... was
// violated", the path with repeated states dropped and no stuttering line, and stops the search; the
// exit status is that of an invariant violation, 12. `-lncheck` plays no part, `off` included.
//
// `Onfly` is the same graph for the branches that can end this way (a tableau with the empty particle,
// a possible error model without conditions). A pair at a state that is not expanded yet waits in
// `pend`, unevaluated; when `expanded` is called for the state its predicates are evaluated, and from
// each pair that holds the graph is followed along the state's recorded steps and the stuttering step,
// through expanded states as far as it goes. The first pair with the empty particle among its tableau
// successors is reported. That is sound for the reason above: the path consists of steps of the
// specification, and stuttering for ever in its last state is always a behaviour.

/// One branch: its tableau and the pairs reached so far.
struct OnflyGroup {
    preds: Vec<Vec<L>>,
    succ: Vec<Vec<u32>>,
    init: Vec<u32>,
    /// the empty particle is among the successors
    to_sink: Vec<bool>,
    /// 64-bit words per state in `seen`
    words: usize,
    /// per state, the particles a pair has been recorded for (as a pair or waiting in `pend`)
    seen: Vec<u64>,
    /// per state not expanded yet: (particle, the pair it is reached from)
    pend: Vec<Vec<(u32, u32)>>,
    n_state: Vec<u32>,
    n_parent: Vec<u32>,
}
pub struct Onfly {
    atoms: Vec<Atom>,
    groups: Vec<OnflyGroup>,
    uses_trace: bool,
}
const NO_PAIR: u32 = u32::MAX;

fn eval_plain(live: &Liveness, x: &LE, s: &StateRef) -> R<bool> {
    match x {
        LE::Bool(v) => Ok(*v),
        LE::Not(a, _) => Ok(!eval_plain(live, a, s)?),
        LE::And(xs, _) => {
            for y in xs {
                if !eval_plain(live, y, s)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        LE::Or(xs, _) => {
            for y in xs {
                if eval_plain(live, y, s)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        LE::Atom { id, lvl } if *lvl <= 1 => live.eval_atom(*id, s, None),
        _ => config_err("TLC cannot handle a temporal formula with an action in a state-level position.".into()),
    }
}

impl OnflyGroup {
    /// Records the pair (state, particle); false if it was recorded before.
    fn mark(&mut self, s: usize, p: u32) -> bool {
        let (w, bit) = (s * self.words + p as usize / 64, 1u64 << (p % 64));
        let new = self.seen[w] & bit == 0;
        self.seen[w] |= bit;
        new
    }
    fn consistent(&self, live: &Liveness, p: u32, s: &StateRef) -> R<bool> {
        for x in &self.preds[p as usize] {
            if !eval_plain(live, x, s)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn add(&mut self, s: usize, parent: u32) -> u32 {
        self.n_state.push(s as u32);
        self.n_parent.push(parent);
        (self.n_state.len() - 1) as u32
    }
    /// State `sid` has been expanded. Returns the pair that ends a counterexample, if there is one now.
    fn step(&mut self, live: &Liveness, ck: &Checker, sid: usize, load: &mut dyn FnMut(&Checker, usize) -> StateRef) -> R<Option<u32>> {
        let n = ck.states.len();
        if self.pend.len() < n {
            self.pend.resize_with(n, Vec::new);
            self.seen.resize(n * self.words, 0);
        }
        let mut cand = std::mem::take(&mut self.pend[sid]);
        if ck.parent[sid] == NO_PARENT {
            for i in 0..self.init.len() {
                let p = self.init[i];
                if self.mark(sid, p) {
                    cand.push((p, NO_PAIR));
                }
            }
        }
        if cand.is_empty() {
            return Ok(None);
        }
        let s = load(ck, sid);
        let mut stack: Vec<(u32, u32)> = vec![];
        live.bind_trace_for_state(sid);
        for (p, parent) in cand {
            if self.consistent(live, p, &s)? {
                let m = self.add(sid, parent);
                if self.to_sink[p as usize] {
                    return Ok(Some(m));
                }
                stack.push((m, p));
            }
        }
        while let Some((m, p)) = stack.pop() {
            let t = self.n_state[m as usize] as usize;
            let steps = ck.succ[t].len();
            // the recorded steps of t, then the stuttering step
            for k in 0..=steps {
                let u = if k < steps { ck.succ[t][k] as usize } else { t };
                for j in 0..self.succ[p as usize].len() {
                    let q = self.succ[p as usize][j];
                    if !self.mark(u, q) {
                        continue;
                    }
                    if u > sid {
                        self.pend[u].push((q, m));
                        continue;
                    }
                    let us = if u == sid { s.clone() } else { load(ck, u) };
                    live.bind_trace_for_state(u);
                    if self.consistent(live, q, &us)? {
                        let m2 = self.add(u, m);
                        if self.to_sink[q as usize] {
                            return Ok(Some(m2));
                        }
                        stack.push((m2, q));
                    }
                }
            }
        }
        Ok(None)
    }
}

/// State `sid` has just been expanded (its successors are recorded, `ck.head` is past it). Returns the
/// result that ends the run: a counterexample to a safety-shaped temporal property that this state
/// completes, or an error in evaluating one. `load` gives an expanded state by its number.
pub(crate) fn expanded(ck: &mut Checker, sid: usize, load: &mut dyn FnMut(&Checker, usize) -> StateRef) -> Option<CheckResult> {
    let mut of = ck.onfly.take()?;
    let c: &Checker = ck;
    let mut live = Liveness::new(c.model, c);
    live.atoms = std::mem::take(&mut of.atoms);
    live.uses_trace = of.uses_trace;
    if live.uses_trace {
        live.var_names = c.model.vars.iter().map(|v| v.name).collect();
    }
    let _trace_guard = if live.uses_trace { Some(crate::stdlib::TracePrefixGuard::enter()) } else { None };
    let _level_guard = if live.uses_trace { Some(LevelGuard::enter(c.ev)) } else { None };
    let mut found: R<Option<CheckResult>> = Ok(None);
    for g in of.groups.iter_mut() {
        match g.step(&live, c, sid, load) {
            Ok(None) => {}
            Err(e) => {
                found = Err(e);
                break;
            }
            Ok(Some(mut m)) => {
                // the path to the pair, in states, without the repetitions of stuttering
                let mut ids: Vec<usize> = vec![];
                loop {
                    let s = g.n_state[m as usize] as usize;
                    if ids.last() != Some(&s) {
                        ids.push(s);
                    }
                    m = g.n_parent[m as usize];
                    if m == NO_PAIR {
                        break;
                    }
                }
                ids.reverse();
                let mut steps: Vec<TraceStep> = vec![];
                for (i, &s) in ids.iter().enumerate() {
                    let action = if i == 0 { None } else { c.succ[ids[i - 1]].iter().position(|t| *t as usize == s).map(|j| c.succ_act[ids[i - 1]][j] as usize) };
                    steps.push(TraceStep { state: load(c, s), action, id: s as i64 });
                }
                let mut r = c.result("liveness");
                if c.model.live_props.len() == 1 {
                    r.name = Some(c.model.live_props[0].name.clone());
                }
                r.trace = Some(steps);
                r.loop_to = Some(-1);
                r.finite = true;
                found = Ok(Some(r));
                break;
            }
        }
    }
    of.atoms = std::mem::take(&mut live.atoms);
    drop(live);
    let r = match found {
        Ok(r) => r,
        Err(e) => Some(c.error(c.describe_err(&e, true), None)),
    };
    ck.onfly = Some(of);
    r
}

struct TraceTrackerState {
    real_live_next: usize,
    var_names: Vec<Name>,
}

thread_local! {
    static TRACE_TRACKER: RefCell<Option<TraceTrackerState>> = const { RefCell::new(None) };
}

struct TraceTrackerGuard(Option<TraceTrackerState>);
impl TraceTrackerGuard {
    fn enter(state: TraceTrackerState) -> Self {
        let prev = TRACE_TRACKER.with(|cell| cell.borrow_mut().replace(state));
        TraceTrackerGuard(prev)
    }
}
impl Drop for TraceTrackerGuard {
    fn drop(&mut self) {
        let prev = self.0.take();
        TRACE_TRACKER.with(|cell| {
            *cell.borrow_mut() = prev;
        });
    }
}

fn def_uses_trace(d: &'static crate::modules::Def, seen: &mut HashSet<usize>) -> bool {
    let d = d.resolved();
    if !seen.insert(d as *const crate::modules::Def as usize) {
        return false;
    }
    if &*d.module.to_string() == "TLCExt" && &*d.name.to_string() == "Trace" {
        return true;
    }
    if let Some(inst) = &d.inst {
        if def_uses_trace(inst.orig, seen) || inst.substs.iter().any(|s| expr_uses_trace(s.e, seen)) {
            return true;
        }
    }
    d.body.get().is_some_and(|b| expr_uses_trace(b, seen))
}

fn expr_uses_trace(n: N, seen: &mut HashSet<usize>) -> bool {
    if let E::App { r, .. } = &n.e {
        match r.get() {
            Res::Def(d) => {
                if def_uses_trace(d, seen) {
                    return true;
                }
            }
            Res::Decl(d) => {
                if let Some(sd) = d.subst.get() {
                    if def_uses_trace(sd, seen) {
                        return true;
                    }
                }
            }
            _ => {}
        }
    } else if let E::Let { defs, .. } = &n.e {
        if defs.iter().any(|d| matches!(d, LetDef::Inst(i) if &*i.module.to_string() == "TLCExt")) {
            return true;
        }
    }
    let mut found = false;
    crate::modules::for_children(n, &mut |c| {
        if !found && expr_uses_trace(c, seen) {
            found = true;
        }
    });
    found
}

pub(crate) fn model_uses_trace(model: &Model) -> bool {
    let mut seen = HashSet::new();
    let preds = model
        .inits
        .iter()
        .chain(&model.invariants)
        .chain(&model.implied_inits)
        .chain(&model.implied_actions)
        .chain(&model.constraints)
        .chain(&model.action_constraints)
        .chain(&model.fairness)
        .chain(&model.live_props)
        .chain(&model.view)
        .chain(&model.alias);
    for p in preds {
        if expr_uses_trace(p.e, &mut seen) {
            return true;
        }
    }
    for a in &model.actions {
        if expr_uses_trace(a.e, &mut seen) {
            return true;
        }
    }
    for pc in &model.postconditions {
        if expr_uses_trace(pc.pred.e, &mut seen) {
            return true;
        }
    }
    false
}

fn action_to_record(model: &Model, action: Option<usize>) -> Value {
    use crate::stdlib::js_names;
    let mk_loc = |loc: &[u32; 4], module: &str| {
        make_record(
            &js_names(&["beginLine", "beginColumn", "endLine", "endColumn", "module"]),
            vec![
                Value::Int(loc[0] as i64),
                Value::Int(loc[1] as i64),
                Value::Int(loc[2] as i64),
                Value::Int(loc[3] as i64),
                Value::Str(str_id(module)),
            ],
        )
    };
    if let Some(ai) = action {
        if let Some(a) = model.actions.get(ai) {
            let loc_rec = mk_loc(&a.loc, &a.module);
            if a.param_vals.is_empty() {
                return make_record(&js_names(&["name", "location"]), vec![Value::Str(str_id(&a.name)), loc_rec]);
            }
            let ctx_names: Vec<StrId> = a.param_vals.iter().map(|(k, _)| str_id(k)).collect();
            let ctx_vals: Vec<Value> = a.param_vals.iter().map(|(_, v)| v.clone()).collect();
            let ctx_rec = make_record(&ctx_names, ctx_vals);
            let params_tup = Value::Tuple(TupleV::rc(a.param_vals.iter().map(|(k, _)| Value::Str(str_id(k))).collect()));
            return make_record(
                &js_names(&["name", "location", "context", "parameters"]),
                vec![Value::Str(str_id(&a.name)), loc_rec, ctx_rec, params_tup],
            );
        }
    }
    make_record(&js_names(&["name", "location"]), vec![Value::Str(str_id("UnnamedAction")), mk_loc(&[0; 4], "--TLA+ BUILTINS--")])
}

/// The record a trace state contributes to `TLCExt!CounterExample`: the value of the ALIAS if the
/// configuration names one, else (or if the ALIAS cannot be evaluated) the variables of the state.
fn trace_state_record(model: &Model, var_names: &[Name], cur: &StateRef, nxt: &StateRef, level: i64) -> Value {
    if let Some(p) = &model.alias {
        let ev = model.ev;
        ev.set_state(cur, Some(nxt));
        ev.init_mode.set(false);
        ev.prime_depth.set(0);
        ev.call_depth.set(0);
        ev.n_assigned.set(0);
        let saved = ev.stats.level.replace(level);
        let alias = ev.eval(p.e, &p.ctx);
        ev.stats.level.set(saved);
        if let Ok(r @ Value::Record(_)) = alias {
            return r;
        }
    }
    crate::stdlib::state_to_record(var_names, cur)
}

/// Builds a Java TLC-compatible `TLCExt!CounterExample` record `[action |-> ..., state |-> ...]`
/// from `result.trace` (including lasso or stuttering back-edges for liveness counterexamples).
pub fn build_counterexample(model: &Model, result: &CheckResult) -> Value {
    let Some(steps) = result.trace.as_ref() else {
        return crate::stdlib::empty_counterexample();
    };
    if steps.is_empty() {
        return crate::stdlib::empty_counterexample();
    }
    let var_names: Vec<Name> = model.vars.iter().map(|v| v.name).collect();
    let mut state_nodes: Vec<Value> = Vec::with_capacity(steps.len());
    let mut action_edges: Vec<Value> = Vec::new();
    for (i, step) in steps.iter().enumerate() {
        let nxt = match (steps.get(i + 1), result.loop_to) {
            (Some(n), _) => &n.state,
            (None, Some(l)) if l >= 0 && (l as usize) < steps.len() => &steps[l as usize].state,
            _ => &step.state,
        };
        let st_rec = trace_state_record(model, &var_names, &step.state, nxt, i as i64 + 1);
        let node = Value::Tuple(TupleV::rc(vec![Value::Int((i + 1) as i64), st_rec]));
        if i > 0 {
            let act_rec = action_to_record(model, step.action);
            let edge = Value::Tuple(TupleV::rc(vec![state_nodes[i - 1].clone(), act_rec, node.clone()]));
            action_edges.push(edge);
        }
        state_nodes.push(node);
    }
    if let Some(loop_idx) = result.loop_to {
        if loop_idx >= 0 && (loop_idx as usize) < state_nodes.len() {
            let act_rec = action_to_record(model, result.loop_action);
            let edge = Value::Tuple(TupleV::rc(vec![
                state_nodes.last().unwrap().clone(),
                act_rec,
                state_nodes[loop_idx as usize].clone(),
            ]));
            action_edges.push(edge);
        } else if loop_idx == -1 && !result.finite {
            // a stuttering step has the action of the step that leads to the last state, as in TLC
            let act_rec = action_to_record(model, steps.last().and_then(|s| s.action));
            let last = state_nodes.last().unwrap().clone();
            let edge = Value::Tuple(TupleV::rc(vec![last.clone(), act_rec, last]));
            action_edges.push(edge);
        }
    }
    let state_set = mk_set(state_nodes).unwrap_or_else(|_| Value::Set(crate::value::empty_set()));
    let action_set = mk_set(action_edges).unwrap_or_else(|_| Value::Set(crate::value::empty_set()));
    make_record(&[str_id("action"), str_id("state")], vec![action_set, state_set])
}

/// The factor by which the number of expanded states grows between two periodic checks.
pub const LNCHECK_GROWTH: usize = 4;

/// A periodic check is due: `ck.head` states have been expanded. Returns the result that ends the run
/// (a violation, or an error in evaluating a temporal formula).
pub(crate) fn periodic(ck: &mut Checker, events: &mut dyn Events) -> Option<CheckResult> {
    let n = ck.head;
    // When `TLCExt!Trace` is used, publish the predecessor trace for state `n` before expanding it,
    // and only run periodic liveness checking when the real periodic liveness schedule is due.
    let tracker_action = TRACE_TRACKER.with(|cell| {
        let mut borrow = cell.borrow_mut();
        let state = borrow.as_mut()?;
        let steps = ck.trace_to(n);
        let prefix: Vec<Value> = steps.iter().map(|st| crate::stdlib::state_to_record(&state.var_names, &st.state)).collect();
        crate::stdlib::set_trace_prefix(ck.state_at(n), prefix);
        let run_live = n >= state.real_live_next;
        if run_live {
            state.real_live_next = n.saturating_mul(LNCHECK_GROWTH).max(n.saturating_add(1));
        }
        Some(run_live)
    });
    if let Some(run_live) = tracker_action {
        ck.live_next = n.saturating_add(1);
        if !run_live {
            return None;
        }
    } else {
        ck.live_next = n.saturating_mul(LNCHECK_GROWTH).max(n.saturating_add(1));
    }
    let mut live = match ck.live.take() {
        Some(l) => l,
        None => {
            if tracker_action.is_none() {
                ck.live_next = usize::MAX;
            }
            return None;
        }
    };
    events.liveness("current", live.branches, ck.depth, ck.generated, n as u64);
    let found = live.check_upto(ck.model, ck, n);
    let branches = live.branches;
    ck.live = Some(live);
    match found {
        Ok(None) => {
            events.liveness("end", branches, ck.depth, ck.generated, n as u64);
            None
        }
        Ok(Some(r)) => Some(r),
        Err(e) => Some(ck.error(ck.describe_err(&e, true), None)),
    }
}

/// Run safety checking, then (if there are temporal properties) liveness checking, then POSTCONDITIONs.
pub fn model_check<'a>(model: &'a Model, opts: CheckOptions, events: &mut dyn Events) -> (CheckResult, Checker<'a>) {
    let uses_trace = model_uses_trace(model);
    let need_live = !model.live_props.is_empty();
    let record = opts.record_graph || need_live || uses_trace;
    let lncheck = opts.lncheck;
    let par = if uses_trace { None } else { opts.par };
    let mut checker = Checker::new(model, CheckOptions { check_deadlock: opts.check_deadlock, record_graph: record, lncheck, par, store: opts.store });
    if need_live && (model.view.is_some() || model.symmetry.is_some()) {
        checker.succ_state = Some(vec![]);
    }
    let mut branches = 0;
    // The temporal formulas are normalised before the search starts (errors in them are reported first),
    // on a checker that has no states yet.
    let mut prepared: Option<Box<PreparedLiveness>> = None;
    match PreparedLiveness::new(model, &checker) {
        Err(r) => return (r, checker),
        Ok(None) => {}
        Ok(Some(p)) => {
            branches = p.branches;
            checker.onfly = p.onfly(model, &checker);
            prepared = Some(Box::new(p));
            events.liveness("branches", branches, checker.depth, checker.generated, checker.state_count() as u64);
        }
    }
    let mut real_live_next = usize::MAX;
    if let (LnCheck::Periodic { first }, true) = (lncheck, branches > 0) {
        checker.live = prepared.take();
        real_live_next = first.max(1);
        checker.live_next = real_live_next;
    }
    let mut result = {
        let _trace_prefix_guard = crate::stdlib::TracePrefixGuard::enter();
        let mut result = {
            let _trace_tracker_guard = if uses_trace {
                checker.live_next = 0;
                let var_names: Vec<Name> = model.vars.iter().map(|v| v.name).collect();
                Some(TraceTrackerGuard::enter(TraceTrackerState { real_live_next, var_names }))
            } else {
                None
            };
            checker.run(events)
        };
        checker.live_next = usize::MAX;
        checker.onfly = None;
        if let Some(p) = checker.live.take() {
            prepared = Some(p);
        }
        if result.status == "ok" && branches > 0 {
            if lncheck == LnCheck::Off {
                events.liveness("off", branches, checker.depth, checker.generated, checker.state_count() as u64);
            } else {
                events.liveness("start", branches, checker.depth, checker.generated, checker.state_count() as u64);
                match prepared.take().unwrap().check_upto(model, &checker, checker.state_count()) {
                    Ok(Some(r)) => result = r,
                    Ok(None) => {}
                    Err(e) => result = checker.error(checker.describe_err(&e, true), None),
                }
                if result.status == "ok" {
                    events.liveness("end", branches, checker.depth, checker.generated, checker.state_count() as u64);
                }
            }
        }
        result
    };
    if !model.postconditions.is_empty() {
        if result.status == "ok" {
            if let Some(r) = check_postconditions_with(model, &checker, None) {
                result = r;
            }
        } else if result.status != "assumption" {
            let ce = build_counterexample(model, &result);
            let _ = check_postconditions_with(model, &checker, Some(ce));
        }
    }
    result.live_branches = branches;
    (result, checker)
}

/// Evaluates the POSTCONDITIONs after a run without errors; returns the error result of the first
/// one that does not hold.
pub fn check_postconditions(model: &Model, checker: &Checker) -> Option<CheckResult> {
    check_postconditions_with(model, checker, None)
}

/// Evaluates the POSTCONDITIONs with an optional `TLCExt!CounterExample` bound; returns the error
/// result of the first postcondition that does not hold.
pub fn check_postconditions_with(model: &Model, checker: &Checker, counterexample: Option<Value>) -> Option<CheckResult> {
    let _ce_guard = crate::stdlib::set_counterexample(counterexample);
    let ev = model.ev;
    for pc in &model.postconditions {
        let at = format!("{} at {}", pc.pred.name, loc_str(&pc.loc, &pc.module));
        ev.set_state(&StateData::blank(0), None);
        ev.init_mode.set(false);
        ev.prime_depth.set(0);
        ev.call_depth.set(0);
        match ev.eval(pc.pred.e, &pc.pred.ctx) {
            Err(e) => {
                let mut result = checker.error(format!("Evaluating postcondition {} failed.\n{}", at, describe(&e)), None);
                result.code = Some(2405);
                return Some(result);
            }
            Ok(Value::Bool(true)) => {}
            Ok(_) => {
                let mut result;
                if pc.possible {
                    result = checker.error(
                        format!("The _POSSIBLE predicate {} was never witnessed.\nOthers may be unwitnessed too; only witnessed predicates appear with a\nnon-zero count in the record printed above.\nSee https://explain.tlapl.us/possible-conditions for additional details.", at),
                        None,
                    );
                    result.code = Some(2780);
                } else {
                    result = checker.error(format!("Postcondition {} is false.", at), None);
                    result.code = Some(2404);
                }
                return Some(result);
            }
        }
    }
    None
}

/// The temporal formulas of a model, normalised once so that many small graphs (the behaviours of
/// simulation mode) can be checked against them.
pub struct PreparedLiveness {
    atoms: Vec<Atom>,
    atom_ids: HashMap<(usize, usize), usize>,
    groups: Vec<Group>,
    pub branches: usize,
    uses_trace: bool,
    /// what `check_upto` keeps from one check of a growing graph to the next: the graph and the values
    /// of the predicates on its states and edges
    kept: Kept,
}
#[derive(Default)]
struct Kept {
    s: usize,
    e_start: Vec<u32>,
    e_to: Vec<u32>,
    e_act: Vec<i32>,
    e_state: Option<Vec<Option<StateRef>>>,
    state_cache: Vec<Vec<u8>>,
    edge_cache: Vec<Vec<u8>>,
}

impl PreparedLiveness {
    /// `Ok(None)`: the model has no temporal properties. `Err`: the result to report.
    pub fn new<'a>(model: &'a Model, checker: &Checker<'a>) -> Result<Option<PreparedLiveness>, CheckResult> {
        if model.live_props.is_empty() {
            return Ok(None);
        }
        let mut live = Liveness::new(model, checker);
        let branches = match live.prepare() {
            Err(e) => {
                let mut r = checker.error(describe(&e), None);
                r.print_summary = false;
                return Err(r);
            }
            Ok(n) => n,
        };
        if branches == 0 && live.tautology {
            let mut r = checker.error("Temporal formula is a tautology (its negation is unsatisfiable).".into(), None);
            r.code = Some(2253);
            r.print_summary = false;
            return Err(r);
        }
        let uses_trace = model_uses_trace(model);
        Ok(Some(PreparedLiveness { atoms: live.atoms, atom_ids: live.atom_ids, groups: live.groups.take().unwrap_or_default(), branches, uses_trace, kept: Kept::default() }))
    }

    /// The branches whose counterexamples can end in a finite prefix (see `Onfly`); None if there are none.
    pub(crate) fn onfly<'a>(&self, model: &'a Model, checker: &Checker<'a>) -> Option<Box<Onfly>> {
        let live = Liveness::new(model, checker);
        let mut groups = vec![];
        for g in &self.groups {
            if matches!(&*g.tf, LE::Bool(_)) || !g.pems.iter().any(|p| p.ae_state.is_empty() && p.ae_action.is_empty() && p.ea.is_empty()) {
                continue;
            }
            let tb = match live.build_tableau(&g.tf) {
                Ok(tb) => tb,
                Err(_) => continue, // reported by the check of the graph
            };
            let sink: Vec<bool> = tb.parts.iter().map(|p| p.set.is_empty()).collect();
            if !sink.iter().any(|x| *x) {
                continue;
            }
            groups.push(OnflyGroup {
                preds: tb.parts.iter().map(|p| p.preds.clone()).collect(),
                succ: tb.parts.iter().map(|p| p.succ.iter().map(|q| *q as u32).collect()).collect(),
                init: tb.init.iter().map(|q| *q as u32).collect(),
                to_sink: tb.parts.iter().map(|p| p.succ.iter().any(|q| sink[*q])).collect(),
                words: tb.parts.len().div_ceil(64),
                seen: vec![],
                pend: vec![],
                n_state: vec![],
                n_parent: vec![],
            });
        }
        if groups.is_empty() {
            return None;
        }
        Some(Box::new(Onfly { atoms: self.atoms.clone(), groups, uses_trace: self.uses_trace }))
    }

    /// Checks the graph recorded in `checker` (states, successors, initial states). Nothing is carried
    /// over from an earlier call: simulation calls this with a new graph every time.
    pub fn check<'a>(&mut self, model: &'a Model, checker: &Checker<'a>) -> R<Option<CheckResult>> {
        self.kept = Kept::default();
        let r = self.check_upto(model, checker, checker.state_count());
        self.kept = Kept::default();
        r
    }

    /// Checks the graph of the first `limit` states of `checker`, which must be the graph of the last
    /// call with more states added (the search expands states in the order of their numbers, and an
    /// expanded state's successors do not change).
    pub fn check_upto<'a>(&mut self, model: &'a Model, checker: &Checker<'a>, limit: usize) -> R<Option<CheckResult>> {
        if self.groups.is_empty() {
            return Ok(None);
        }
        let mut live = Liveness::new(model, checker);
        live.atoms = std::mem::take(&mut self.atoms);
        live.atom_ids = std::mem::take(&mut self.atom_ids);
        live.uses_trace = self.uses_trace;
        if live.uses_trace {
            live.var_names = model.vars.iter().map(|v| v.name).collect();
        }
        let _trace_guard = if self.uses_trace { Some(crate::stdlib::TracePrefixGuard::enter()) } else { None };
        let _level_guard = if self.uses_trace { Some(LevelGuard::enter(checker.ev)) } else { None };
        let k = std::mem::take(&mut self.kept);
        live.s = k.s;
        live.e_start = k.e_start;
        live.e_to = k.e_to;
        live.e_act = k.e_act;
        live.e_state = k.e_state;
        live.state_cache = k.state_cache;
        live.edge_cache = k.edge_cache;
        live.build_graph(limit);
        live.compile_atoms();
        // Eagerly evaluate fairness `ENABLED <<A>>_v` atoms across newly expanded states (matching TLC's
        // LiveCheck state-predicate evaluation, populating `state_cache` with zero redundant work).
        let mut found = Ok(None);
        let mut pre_err = None;
        for id in 0..live.atoms.len() {
            if matches!(live.atoms[id].kind, AtomKind::EnabledAngle(..)) {
                if live.state_cache[id].is_empty() {
                    live.state_cache[id].resize(live.s, 0);
                }
                if let (Some(pg), Some(bp)) = (checker.packed_graph.as_ref(), live.bp_enabled.get(id).and_then(|x| x.as_ref())) {
                    let mut all_ok = true;
                    for s in 0..live.s {
                        if live.state_cache[id][s] == 0 {
                            if let Some(v) = bp.eval(pg, s) {
                                live.state_cache[id][s] = if v { 2 } else { 1 };
                            } else {
                                all_ok = false;
                                break;
                            }
                        }
                    }
                    if all_ok {
                        continue;
                    }
                }
                for s in 0..live.s {
                    if live.state_cache[id][s] == 0 {
                        live.bind_trace_for_state(s);
                        let st = checker.state_at(s);
                        match live.eval_atom(id, &st, None) {
                            Ok(v) => live.state_cache[id][s] = if v { 2 } else { 1 },
                            Err(e) => {
                                pre_err = Some(e);
                                break;
                            }
                        }
                    }
                }
                if pre_err.is_some() {
                    break;
                }
            }
        }
        if let Some(e) = pre_err {
            found = Err(e);
        } else {
            for g in &self.groups {
                match live.check_group(&g.tf, &g.pems) {
                    Ok(None) => {}
                    r => {
                        found = r;
                        break;
                    }
                }
            }
        }
        self.atoms = live.atoms;
        self.atom_ids = live.atom_ids;
        self.kept = Kept { s: live.s, e_start: live.e_start, e_to: live.e_to, e_act: live.e_act, e_state: live.e_state, state_cache: live.state_cache, edge_cache: live.edge_cache };
        found
    }
}

