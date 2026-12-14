//! Module loading, symbol tables and static name resolution (port of modules.ts).
use crate::ast::*;
use crate::eval::{Ctx, Evaluator};
use crate::intern::*;
use crate::parser::parse_module;
use crate::value::Value;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub struct Decl {
    pub is_var: bool,
    pub name: Name,
    pub arity: usize,
    pub idx: Cell<i32>, // variable index (vars only; assigned for the root module)
    pub module: Name,
    pub value: RefCell<Option<Value>>,     // constants: value from the config
    pub subst: Cell<Option<&'static Def>>, // constants: replaced by a definition (C <- Def)
}

pub type NativeFn = fn(&Evaluator, &[Value]) -> R<Value>;
pub enum BFn {
    Native(NativeFn),
    Const(Value),
    /// constant operator defined by `F(v1, ..., vn) = value` lines in the config
    Table(RefCell<Vec<(Vec<Value>, Value)>>, Name),
}
pub struct Builtin {
    pub f: BFn,
    pub ops: u32,   // bit i set: argument i is operator-valued
    pub lazy: bool, // receives unevaluated thunks
    /// integer operators the evaluator computes inline: 1 +, 2 -, 3 <, 4 >, 5 <=, 6 >= (0: none)
    pub arith: u8,
}

pub struct Inst {
    pub orig: &'static Def,
    pub substs: Rc<Vec<InstSubst>>,
    pub nparams: usize,
    pub env_cache: RefCell<Option<Option<Rc<Ctx>>>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct HoCall {
    pub param_idx: usize,
    pub arg_specs: Vec<(i8, Vec<usize>)>,
    pub max_result: i8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct OpLevelSig {
    pub base_level: i8,
    pub max_param: Vec<i8>,
    pub weight: Vec<bool>,
    pub ho_calls: Vec<HoCall>,
}

impl OpLevelSig {
    fn init(arity: usize) -> Self {
        OpLevelSig { base_level: 0, max_param: vec![3; arity], weight: vec![false; arity], ho_calls: vec![] }
    }
    fn join_from(&mut self, other: &OpLevelSig) -> bool {
        let mut changed = false;
        if other.base_level > self.base_level {
            self.base_level = other.base_level;
            changed = true;
        }
        for i in 0..self.max_param.len().min(other.max_param.len()) {
            if other.max_param[i] < self.max_param[i] {
                self.max_param[i] = other.max_param[i];
                changed = true;
            }
            if other.weight[i] && !self.weight[i] {
                self.weight[i] = true;
                changed = true;
            }
        }
        for hc in &other.ho_calls {
            if !self.ho_calls.contains(hc) {
                self.ho_calls.push(hc.clone());
                changed = true;
            }
        }
        changed
    }
}

pub struct Def {
    pub name: Name,
    pub params: Vec<Param>,
    pub body: Cell<Option<N>>,
    pub module: Name,
    pub local: bool,
    pub loc: Loc,
    pub builtin: Cell<Option<&'static Builtin>>,
    pub inst: Option<Inst>,
    pub cache: RefCell<Option<Value>>,
    pub level: Cell<i8>,
    pub over: Cell<Option<&'static Def>>, // config replacement (Op <- Other)
    pub refs: RefCell<Option<Rc<RefCell<HashSet<Name>>>>>,
    pub enabled_only: RefCell<Vec<Option<bool>>>,
    pub(crate) level_sig: RefCell<Option<OpLevelSig>>,
}
impl Def {
    pub fn new(name: Name, params: Vec<Param>, body: Option<N>, module: Name, local: bool, loc: Loc) -> Def {
        Def {
            name,
            params,
            body: Cell::new(body),
            module,
            local,
            loc,
            builtin: Cell::new(None),
            inst: None,
            cache: RefCell::new(None),
            level: Cell::new(-1),
            over: Cell::new(None),
            refs: RefCell::new(None),
            enabled_only: RefCell::new(Vec::new()),
            level_sig: RefCell::new(None),
        }
    }
    #[inline]
    pub fn resolved(&'static self) -> &'static Def {
        match self.over.get() {
            Some(d) => d,
            None => self,
        }
    }
    /// Follows `over` links safely with Floyd cycle detection so cyclic overrides can never hang (F-15).
    pub fn resolved_chain(&'static self) -> &'static Def {
        let mut slow = self;
        let mut fast = self;
        loop {
            let Some(n1) = fast.over.get() else {
                return fast;
            };
            fast = n1;
            let Some(n2) = fast.over.get() else {
                return fast;
            };
            fast = n2;
            slow = slow.over.get().unwrap();
            if std::ptr::eq(slow, fast) {
                return self;
            }
        }
    }
}
pub fn leak<T>(x: T) -> &'static T {
    Box::leak(Box::new(x))
}

#[derive(Copy, Clone)]
pub enum Sym {
    Decl(&'static Decl),
    Def(&'static Def),
}
impl Sym {
    fn same(&self, o: &Sym) -> bool {
        match (self, o) {
            (Sym::Decl(a), Sym::Decl(b)) => std::ptr::eq(*a, *b),
            (Sym::Def(a), Sym::Def(b)) => std::ptr::eq(*a, *b),
            _ => false,
        }
    }
    pub fn module(&self) -> Name {
        match self {
            Sym::Decl(d) => d.module,
            Sym::Def(d) => d.module,
        }
    }
    fn is_inst(&self) -> bool {
        matches!(self, Sym::Def(d) if d.inst.is_some())
    }
    fn kind_and_arity(&self) -> (u8, usize) {
        match self {
            Sym::Decl(d) => (if d.is_var { 1 } else { 2 }, if d.is_var { 0 } else { d.arity }),
            Sym::Def(d) => (3, d.resolved().params.len()),
        }
    }
}

/// Insertion-ordered map (JS Map semantics: re-setting a key keeps its position).
#[derive(Default, Clone)]
pub struct OrdMap {
    idx: HashMap<Name, usize>,
    pub items: Vec<(Name, Sym)>,
}
impl OrdMap {
    pub fn get(&self, k: Name) -> Option<Sym> {
        self.idx.get(&k).map(|&i| self.items[i].1)
    }
    pub fn set(&mut self, k: Name, v: Sym) {
        match self.idx.get(&k) {
            Some(&i) => self.items[i].1 = v,
            None => {
                self.idx.insert(k, self.items.len());
                self.items.push((k, v));
            }
        }
    }
}

pub struct Assume {
    pub e: N,
    pub name: Option<Name>,
    pub module: Name,
    /// AXIOM: parsed and resolved like ASSUME, but TLC does not evaluate it (SpecProcessor.assumptionIsAxiom).
    pub axiom: bool,
}

#[derive(Default)]
pub struct ModuleInfo {
    pub name: Option<Name>,
    pub syms: OrdMap,
    pub exports: OrdMap,
    pub consts: Vec<&'static Decl>,
    pub vars: Vec<&'static Decl>,
    pub assumes: Vec<&'static Assume>,
    pub own_defs: Vec<&'static Def>,
    pub inst_prefixes: HashSet<Name>,
    /// Compatible duplicate VARIABLE declarations brought in via EXTENDS: (alias, canonical).
    pub var_aliases: Vec<(&'static Decl, &'static Decl)>,
    pub(crate) submodules: HashMap<Name, Rc<ModuleInfo>>,
    pub(crate) decl_max_level: HashMap<Name, i8>,
}

pub type SourceResolver = Box<dyn Fn(&str) -> Option<String>>;

#[derive(Clone)]
struct ScopeEntry {
    name: Name,
    used: bool,
    ld: Option<LocalDef>,
    arity: usize,
    let_def: Option<&'static DefNode>,
    inst_def: Option<&'static Def>,
    is_inst_prefix: bool,
}

impl ScopeEntry {
    fn bound(name: Name) -> Self {
        ScopeEntry { name, used: false, ld: None, arity: 0, let_def: None, inst_def: None, is_inst_prefix: false }
    }
    fn param(p: &Param) -> Self {
        ScopeEntry { name: p.name, used: false, ld: None, arity: p.arity, let_def: None, inst_def: None, is_inst_prefix: false }
    }
    fn rec_fn(name: Name) -> Self {
        ScopeEntry { name, used: false, ld: Some(LocalDef::Fn), arity: 0, let_def: None, inst_def: None, is_inst_prefix: false }
    }
}

type Scope = Vec<ScopeEntry>;

#[derive(Copy, Clone, PartialEq, Eq)]
enum ExpectedArg {
    Exact(usize),
    AnyOp,
}

fn expected_def_arg(d: &'static Def, i: usize) -> ExpectedArg {
    let rd = d.resolved();
    if let Some(bi) = rd.builtin.get() {
        if i < 32 && (bi.ops & (1u32 << i)) != 0 {
            return match name_str(rd.name).as_ref() {
                "SelectSeq" | "BagOfAll" => ExpectedArg::Exact(1),
                "SortSeq" | "TLCGetAndSet" => ExpectedArg::Exact(2),
                _ => ExpectedArg::AnyOp,
            };
        }
        return ExpectedArg::Exact(0);
    }
    if let Some(inst) = &rd.inst {
        if i < inst.nparams {
            return ExpectedArg::Exact(rd.params.get(i).map_or(0, |p| p.arity));
        }
        return expected_def_arg(inst.orig, i - inst.nparams);
    }
    ExpectedArg::Exact(rd.params.get(i).map_or(0, |p| p.arity))
}

fn is_fixed_builtin_op(s: &str) -> bool {
    matches!(
        s,
        "/\\" | "\\/" | "~" | "=>" | "<=>" | "=" | "/=" | "\\in" | "\\notin" | "\\subseteq" | "\\cup" | "\\cap" | "\\" | "\\X" | "'" | "[]" | "<>" | "~>" | "-+->" | "\\cdot"
    )
}

fn is_builtin_sym_name(nm: Name, globals: &OrdMap) -> bool {
    globals.get(nm).is_some() || is_fixed_builtin_op(&name_str(nm))
}

thread_local! {
    static STRICT_SANY_TLS: Cell<bool> = const { Cell::new(false) };
}

pub struct StrictSanyGuard(bool, std::marker::PhantomData<*const ()>);

impl StrictSanyGuard {
    pub fn enter(strict: bool) -> Self {
        let prev = STRICT_SANY_TLS.with(|c| c.replace(strict));
        StrictSanyGuard(prev, std::marker::PhantomData)
    }
}

impl Drop for StrictSanyGuard {
    fn drop(&mut self) {
        STRICT_SANY_TLS.with(|c| c.set(self.0));
    }
}

pub fn strict_sany_enabled() -> bool {
    STRICT_SANY_TLS.with(|c| c.get())
        || std::env::var("FASTTLC_STRICT_SANY").map_or(false, |v| v == "1" || v.eq_ignore_ascii_case("true"))
}

pub struct Loader {
    pub modules: HashMap<Name, Rc<ModuleInfo>>,
    pub builtins: HashMap<Name, Rc<ModuleInfo>>,
    pub resolve_source: SourceResolver,
    pub load_order: Vec<Name>,
    loading: HashSet<Name>,
    pub globals: OrdMap,
    extra_sources: HashMap<String, String>,
    /// name resolution: the identifiers bound and the labels met since the enclosing definition or label
    lab: (Vec<Name>, Vec<Name>),
    /// names declared/defined earlier in source order (used for binder collision checks in all modes,
    /// and for top-level forward-ref restriction when `strict_forward` is true)
    declared_visible: Option<HashSet<Name>>,
    /// when `--strict-sany` is active, restricts top-level symbol lookup to `declared_visible`
    strict_forward: bool,
    /// nesting depth inside EXCEPT value expressions (`@` is only valid when > 0; F-50)
    except_val_depth: usize,
    /// instantiated target modules keyed by `*const InstNode as usize` for level checking
    inst_targets: HashMap<usize, Rc<ModuleInfo>>,
}

fn sem_err<T>(msg: String, loc: Option<Loc>, module: Name) -> R<T> {
    Err(Box::new(Fail::Tla(TlaError { msg, loc, module: Some(name_str(module).to_string()), kind: "semantic" })))
}

fn contains_ptr<T>(v: &[&'static T], x: &'static T) -> bool {
    v.iter().any(|y| std::ptr::eq(*y, x))
}

type LevelInst = (&'static InstNode, Rc<Vec<InstSubst>>, Rc<ModuleInfo>);

impl Loader {
    pub fn new(resolve_source: SourceResolver, builtins: HashMap<Name, Rc<ModuleInfo>>) -> Loader {
        Loader {
            modules: HashMap::new(),
            builtins,
            resolve_source,
            load_order: vec![],
            loading: HashSet::new(),
            globals: OrdMap::default(),
            extra_sources: HashMap::new(),
            lab: Default::default(),
            declared_visible: None,
            strict_forward: false,
            except_val_depth: 0,
            inst_targets: HashMap::new(),
        }
    }

    fn scan_extra_modules(&mut self, src: &str) {
        // /^[ \t]*-{4,}[ \t]*MODULE[ \t]+(\w+)[ \t]*-{4,}/gm
        let mut first = true;
        let mut offset = 0usize;
        let mut nl = 0usize;
        for line in src.split('\n') {
            let b = line.as_bytes();
            let mut i = 0;
            let ws = |i: &mut usize| {
                while *i < b.len() && (b[*i] == b' ' || b[*i] == b'\t') {
                    *i += 1;
                }
            };
            let dashes = |i: &mut usize| -> bool {
                let s = *i;
                while *i < b.len() && b[*i] == b'-' {
                    *i += 1;
                }
                *i - s >= 4
            };
            ws(&mut i);
            let mut found: Option<String> = None;
            if dashes(&mut i) {
                ws(&mut i);
                if line[i..].starts_with("MODULE") {
                    i += 6;
                    let s = i;
                    ws(&mut i);
                    if i > s {
                        let w = i;
                        while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                            i += 1;
                        }
                        if i > w {
                            let word = &line[w..i];
                            ws(&mut i);
                            if dashes(&mut i) {
                                found = Some(word.to_string());
                            }
                        }
                    }
                }
            }
            if let Some(w) = found {
                if first {
                    first = false;
                } else if !self.extra_sources.contains_key(&w) {
                    self.extra_sources.insert(w, "\n".repeat(nl) + &src[offset..]);
                }
            }
            offset += line.len() + 1;
            nl += 1;
        }
    }

    pub fn load(&mut self, name: Name, from: Option<Name>) -> R<Rc<ModuleInfo>> {
        if let Some(m) = self.modules.get(&name) {
            return Ok(m.clone());
        }
        if let Some(b) = self.builtins.get(&name) {
            let b = b.clone();
            self.modules.insert(name, b.clone());
            return Ok(b);
        }
        if self.loading.contains(&name) {
            return sem_err(format!("Circular dependency among modules involving {}", name), None, name);
        }
        let mut src = (self.resolve_source)(&name_str(name));
        // A file may hold several top-level modules; the later ones are found by name when no file exists.
        match &src {
            None => src = self.extra_sources.get(&*name_str(name)).cloned(),
            Some(s) => {
                let s = s.clone();
                self.scan_extra_modules(&s)
            }
        }
        let src = match src {
            Some(s) => s,
            None => {
                let msg = format!("Cannot find source file for module {}{}.", name, from.map(|f| format!(" imported in module {}", f)).unwrap_or_default());
                return Err(Box::new(Fail::Tla(TlaError { msg, loc: None, module: from.map(|f| name_str(f).to_string()), kind: "semantic" })));
            }
        };
        self.loading.insert(name);
        let ast: &'static ModuleNode = leak(parse_module(&src, &name_str(name))?);
        if ast.name != name {
            return sem_err(format!("File name '{}' does not match the name '{}' of the top level module it contains.", name, ast.name), None, name);
        }
        let info = Rc::new(self.process(ast, None)?);
        self.loading.remove(&name);
        self.modules.insert(name, info.clone());
        self.load_order.push(name);
        Ok(info)
    }

    fn build_inst_substs(
        &self,
        target_mod: &ModuleInfo,
        target_mod_name: Name,
        raw_substs: &'static [(Name, Node)],
        loc: Loc,
        me: Name,
    ) -> R<Rc<Vec<InstSubst>>> {
        let mut explicit: HashMap<Name, N> = HashMap::new();
        for (sn, se) in raw_substs {
            if !target_mod.consts.iter().any(|c| c.name == *sn)
                && !target_mod.vars.iter().any(|v| v.name == *sn)
            {
                return sem_err(
                    format!(
                        "Identifier '{}' in WITH clause is not a CONSTANT or VARIABLE of module {}.",
                        sn, target_mod_name
                    ),
                    Some(se.loc),
                    me,
                );
            }
            if explicit.insert(*sn, se).is_some() {
                return sem_err(
                    format!(
                        "Multiple substitutions for identifier '{}' in INSTANCE of module {}.",
                        sn, target_mod_name
                    ),
                    Some(se.loc),
                    me,
                );
            }
        }
        let mut substs: Vec<InstSubst> = Vec::with_capacity(target_mod.consts.len() + target_mod.vars.len());
        for d in target_mod.consts.iter().chain(target_mod.vars.iter()) {
            let e: N = match explicit.get(&d.name) {
                Some(e) => *e,
                None => leak(Node::new(
                    loc,
                    E::App { name: d.name, args: vec![], sel: None, r: Cell::new(Res::None), implicit: true },
                )),
            };
            substs.push(InstSubst { name: d.name, e, arity: d.arity });
        }
        Ok(Rc::new(substs))
    }

    fn process(&mut self, ast: &'static ModuleNode, outer: Option<&ModuleInfo>) -> R<ModuleInfo> {
        let mut info = ModuleInfo { name: Some(ast.name), ..Default::default() };
        if let Some(o) = outer {
            for (k, v) in &o.syms.items {
                info.syms.set(*k, *v);
            }
            for p in &o.inst_prefixes {
                info.inst_prefixes.insert(*p);
            }
        }
        let mut extended: HashSet<Name> = HashSet::new();
        let strict = strict_sany_enabled();
        #[allow(clippy::too_many_arguments)]
        fn add(
            info: &mut ModuleInfo,
            globals: &OrdMap,
            from_extends: bool,
            me: Name,
            name: Name,
            sym: Sym,
            local: bool,
            loc: Loc,
        ) -> R<()> {
            if is_builtin_sym_name(name, globals) {
                return sem_err(format!("Symbol {} is a built-in operator, and cannot be redefined.", name), Some(loc), me);
            }
            if let Some(prev) = info.syms.get(name) {
                if !prev.same(&sym) {
                    let own = sym.module() == me && !sym.is_inst();
                    if !own {
                        let (pk, pa) = prev.kind_and_arity();
                        let (sk, sa) = sym.kind_and_arity();
                        if pk != sk || (!from_extends && pa != sa) {
                            return sem_err(format!("Multiply-defined symbol '{}' in module {}", name, me), Some(loc), me);
                        }
                        return Ok(()); // imported symbols: first one wins
                    }
                    let compatible_decl = matches!(sym, Sym::Decl(_)) && prev.kind_and_arity() == sym.kind_and_arity();
                    if !compatible_decl {
                        return sem_err(format!("Multiply-defined symbol '{}' in module {}", name, me), Some(loc), me);
                    }
                }
            }
            info.syms.set(name, sym);
            if !local {
                info.exports.set(name, sym);
            }
            Ok(())
        }
        let mut init_visible: HashSet<Name> = HashSet::new();
        if let Some(o) = outer {
            for (k, _) in &o.syms.items {
                init_visible.insert(*k);
            }
            for p in &o.inst_prefixes {
                init_visible.insert(*p);
            }
        }
        let me = ast.name;
        for m in &ast.extends {
            let ext = self.load(*m, Some(me))?;
            for (k, v) in &ext.exports.items {
                add(&mut info, &self.globals, true, me, *k, *v, false, [0; 4])?;
                extended.insert(*k);
                init_visible.insert(*k);
            }
            for c in &ext.consts {
                if !contains_ptr(&info.consts, c) && !info.consts.iter().any(|x| x.name == c.name) {
                    info.consts.push(c);
                }
            }
            for v in &ext.vars {
                if let Some(&canon) = info.vars.iter().find(|x| x.name == v.name) {
                    if !std::ptr::eq(canon, *v) {
                        info.var_aliases.push((*v, canon));
                    }
                } else {
                    info.vars.push(v);
                }
            }
            for &(alias, canon) in &ext.var_aliases {
                let target = info.vars.iter().find(|x| x.name == canon.name).copied().unwrap_or(canon);
                info.var_aliases.push((alias, target));
            }
            for a in &ext.assumes {
                if !contains_ptr(&info.assumes, a) {
                    info.assumes.push(a);
                }
            }
        }
        enum ModuleStep {
            Expose(Name),
            Recursive(Name, usize, Loc),
            Def(&'static Def),
            Theorem { def: Option<&'static Def>, e: N, ap: Option<&'static AssumeProveBody>, proof: &'static ProofRefs },
            Assume(&'static Assume, Option<Name>),
            Instance(&'static InstNode, Rc<Vec<InstSubst>>, Vec<Name>, Rc<ModuleInfo>),
        }
        let mut steps: Vec<ModuleStep> = vec![];
        let mut theorem_defs: Vec<&'static Def> = vec![];
        let mut level_theorems: Vec<(N, Option<&'static AssumeProveBody>)> = vec![];
        let mut level_instances: Vec<LevelInst> = vec![];
        for u in &ast.units {
            match u {
                Unit::Variables(names) => {
                    for n in names {
                        if let Some(Sym::Decl(prev)) = info.syms.get(*n) {
                            if prev.is_var {
                                if !info.vars.iter().any(|x| x.name == *n) {
                                    info.vars.push(prev);
                                }
                                steps.push(ModuleStep::Expose(*n));
                                continue;
                            }
                        }
                        let d = leak(Decl { is_var: true, name: *n, arity: 0, idx: Cell::new(-1), module: me, value: RefCell::new(None), subst: Cell::new(None) });
                        add(&mut info, &self.globals, false, me, *n, Sym::Decl(d), false, [0; 4])?;
                        info.vars.push(d);
                        steps.push(ModuleStep::Expose(*n));
                    }
                }
                Unit::Constants(decls) => {
                    for p in decls {
                        if let Some(Sym::Decl(prev)) = info.syms.get(p.name) {
                            if !prev.is_var && prev.arity == p.arity {
                                if !info.consts.iter().any(|x| x.name == p.name) {
                                    info.consts.push(prev);
                                }
                                steps.push(ModuleStep::Expose(p.name));
                                continue;
                            }
                        }
                        let d = leak(Decl { is_var: false, name: p.name, arity: p.arity, idx: Cell::new(-1), module: me, value: RefCell::new(None), subst: Cell::new(None) });
                        add(&mut info, &self.globals, false, me, p.name, Sym::Decl(d), false, [0; 4])?;
                        info.consts.push(d);
                        steps.push(ModuleStep::Expose(p.name));
                    }
                }
                Unit::Def(dn) => {
                    let def = leak(Def::new(dn.name, dn.params.clone(), Some(&dn.body), me, dn.local, dn.loc));
                    add(&mut info, &self.globals, false, me, dn.name, Sym::Def(def), dn.local, dn.loc)?;
                    info.own_defs.push(def);
                    steps.push(ModuleStep::Def(def));
                }
                Unit::Instance(u) => {
                    // importInstance
                    let m = match info.submodules.get(&u.module) {
                        Some(m) => m.clone(),
                        None => self.load(u.module, Some(me))?,
                    };
                    let substs = self.build_inst_substs(&m, u.module, &u.substs, u.loc, me)?;
                    self.inst_targets.insert(u as *const InstNode as usize, m.clone());
                    let prefix = u.name;
                    if let Some(p) = prefix {
                        info.inst_prefixes.insert(p);
                    }
                    let mut inst_names: Vec<Name> = vec![];
                    for (nm, sym) in &m.exports.items {
                        let sd = match sym {
                            Sym::Def(d) => *d,
                            _ => continue,
                        };
                        if sd.builtin.get().is_some() && prefix.is_none() {
                            add(&mut info, &self.globals, false, me, *nm, *sym, u.local, sd.loc)?;
                            inst_names.push(*nm);
                            continue;
                        }
                        if substs.is_empty() && u.params.is_empty() && prefix.is_none() {
                            add(&mut info, &self.globals, false, me, *nm, *sym, u.local, sd.loc)?;
                            inst_names.push(*nm);
                            continue;
                        }
                        let dname = match prefix {
                            Some(p) => name(&format!("{}!{}", p, nm)),
                            None => *nm,
                        };
                        let mut params = u.params.clone();
                        params.extend(sd.params.iter().cloned());
                        let mut def = Def::new(dname, params, None, me, u.local, sd.loc);
                        def.inst = Some(Inst { orig: sd, substs: substs.clone(), nparams: u.params.len(), env_cache: RefCell::new(None) });
                        let def = leak(def);
                        add(&mut info, &self.globals, false, me, dname, Sym::Def(def), u.local, sd.loc)?;
                        inst_names.push(dname);
                    }
                    level_instances.push((u, substs.clone(), m.clone()));
                    steps.push(ModuleStep::Instance(u, substs, inst_names, m));
                }
                Unit::Assume { name: nm, e, loc, axiom } => {
                    let a = leak(Assume { e, name: *nm, module: me, axiom: *axiom });
                    info.assumes.push(a);
                    if let Some(nm) = nm {
                        let def = leak(Def::new(*nm, vec![], Some(e), me, false, *loc));
                        add(&mut info, &self.globals, false, me, *nm, Sym::Def(def), false, *loc)?;
                    }
                    steps.push(ModuleStep::Assume(a, *nm));
                }
                Unit::Theorem { name: nm, e, ap, proof, loc } => {
                    let def = if let Some(nm) = nm {
                        let d = leak(Def::new(*nm, vec![], Some(e), me, false, *loc));
                        add(&mut info, &self.globals, false, me, *nm, Sym::Def(d), false, *loc)?;
                        if ap.is_none() {
                            info.own_defs.push(d);
                        }
                        theorem_defs.push(d);
                        Some(d)
                    } else {
                        None
                    };
                    level_theorems.push((e, ap.as_ref()));
                    steps.push(ModuleStep::Theorem { def, e, ap: ap.as_ref(), proof });
                }
                Unit::Module(m) => {
                    let i = self.process(m, Some(&info))?;
                    info.submodules.insert(m.name, Rc::new(i));
                }
                Unit::Recursive(decls, loc) => {
                    for p in decls {
                        steps.push(ModuleStep::Recursive(p.name, p.arity, *loc));
                    }
                }
            }
        }
        // pass 2: unified SANY name, scope, arity, LET, INSTANCE, THEOREM, and @ resolution
        let prev_vis = self.declared_visible.replace(init_visible);
        let prev_strict_fwd = self.strict_forward;
        let prev_except = self.except_val_depth;
        self.strict_forward = strict;
        self.except_val_depth = 0;
        let res: R<()> = (|| {
            let mut pending_rec: HashMap<Name, (usize, Loc)> = HashMap::new();
            for step in steps {
                match step {
                    ModuleStep::Expose(nm) => {
                        if let Some(v) = self.declared_visible.as_mut() {
                            v.insert(nm);
                        }
                    }
                    ModuleStep::Recursive(nm, arity, loc) => {
                        if is_builtin_sym_name(nm, &self.globals) {
                            return sem_err(format!("Symbol {} is a built-in operator, and cannot be redefined.", nm), Some(loc), me);
                        }
                        if self.declared_visible.as_ref().is_some_and(|v| v.contains(&nm)) || pending_rec.contains_key(&nm) {
                            return sem_err(format!("Multiply-defined symbol '{}' in module {}", nm, me), Some(loc), me);
                        }
                        match info.syms.get(nm) {
                            Some(Sym::Def(d)) if d.module == me && d.inst.is_none() && !contains_ptr(&theorem_defs, d) && d.params.len() == arity => {
                                pending_rec.insert(nm, (arity, loc));
                                if let Some(v) = self.declared_visible.as_mut() {
                                    v.insert(nm);
                                }
                            }
                            Some(Sym::Def(d)) if d.module == me && d.inst.is_none() && !contains_ptr(&theorem_defs, d) => {
                                return sem_err(
                                    format!("RECURSIVE declaration '{}' has arity {}, but definition has arity {}.", nm, arity, d.params.len()),
                                    Some(d.loc),
                                    me,
                                );
                            }
                            _ => {
                                return sem_err(format!("Symbol {} declared in RECURSIVE statement but not defined.", nm), Some(loc), me);
                            }
                        }
                    }
                    ModuleStep::Def(d) => {
                        if let Some((rec_arity, _)) = pending_rec.remove(&d.name) {
                            if d.params.len() != rec_arity {
                                return sem_err(
                                    format!("Definition of {} has different arity than its RECURSIVE declaration.", d.name),
                                    Some(d.loc),
                                    me,
                                );
                            }
                        } else {
                            if is_builtin_sym_name(d.name, &self.globals) {
                                return sem_err(format!("Symbol {} is a built-in operator, and cannot be redefined.", d.name), Some(d.loc), me);
                            }
                            if self.declared_visible.as_ref().is_some_and(|v| v.contains(&d.name)) {
                                return sem_err(format!("Multiply-defined symbol '{}' in module {}", d.name, me), Some(d.loc), me);
                            }
                        }
                        let mut scope: Scope = Vec::with_capacity(d.params.len());
                        for p in &d.params {
                            if p.name == d.name {
                                return sem_err(format!("Operator {} already defined or declared.", d.name), Some(d.loc), me);
                            }
                            self.check_bind(p.name, &scope, d.loc, me)?;
                            scope.push(ScopeEntry::param(p));
                        }
                        let body = d.body.get().unwrap();
                        self.lab = Default::default();
                        self.except_val_depth = 0;
                        self.resolve(body, &mut scope, &info)?;
                        if let Some(v) = self.declared_visible.as_mut() {
                            v.insert(d.name);
                        }
                    }
                    ModuleStep::Theorem { def, e, ap, proof } => {
                        if let Some(d) = def {
                            if is_builtin_sym_name(d.name, &self.globals) {
                                return sem_err(format!("Symbol {} is a built-in operator, and cannot be redefined.", d.name), Some(d.loc), me);
                            }
                            if self.declared_visible.as_ref().is_some_and(|v| v.contains(&d.name)) {
                                return sem_err(format!("Multiply-defined symbol '{}' in module {}", d.name, me), Some(d.loc), me);
                            }
                        }
                        self.lab = Default::default();
                        self.except_val_depth = 0;
                        let mut scope: Scope = vec![];
                        if let Some(ap_body) = ap {
                            self.resolve_assume_prove(ap_body, Some(proof), &mut scope, &info)?;
                        } else {
                            self.resolve(e, &mut scope, &info)?;
                            self.resolve_proof_refs(proof, &mut scope, &info)?;
                        }
                        if let Some(d) = def {
                            if let Some(v) = self.declared_visible.as_mut() {
                                v.insert(d.name);
                            }
                        }
                    }
                    ModuleStep::Assume(a, opt_nm) => {
                        if let Some(nm) = opt_nm {
                            if is_builtin_sym_name(nm, &self.globals) {
                                return sem_err(format!("Symbol {} is a built-in operator, and cannot be redefined.", nm), Some(a.e.loc), me);
                            }
                            if self.declared_visible.as_ref().is_some_and(|v| v.contains(&nm)) {
                                return sem_err(format!("Multiply-defined symbol '{}' in module {}", nm, me), Some(a.e.loc), me);
                            }
                        }
                        self.lab = Default::default();
                        self.except_val_depth = 0;
                        self.resolve(a.e, &mut vec![], &info)?;
                        if let Some(nm) = opt_nm {
                            if let Some(v) = self.declared_visible.as_mut() {
                                v.insert(nm);
                            }
                        }
                    }
                    ModuleStep::Instance(u, substs, inst_names, _target_mod) => {
                        if let Some(prefix) = u.name {
                            if is_builtin_sym_name(prefix, &self.globals) {
                                return sem_err(format!("Symbol {} is a built-in operator, and cannot be redefined.", prefix), Some(u.loc), me);
                            }
                            if self.declared_visible.as_ref().is_some_and(|v| v.contains(&prefix)) {
                                return sem_err(format!("Multiply-defined symbol '{}' in module {}", prefix, me), Some(u.loc), me);
                            }
                        }
                        let mut scope: Scope = Vec::with_capacity(u.params.len());
                        for p in &u.params {
                            if u.name == Some(p.name) {
                                return sem_err(format!("Operator {} already defined or declared.", p.name), Some(u.loc), me);
                            }
                            self.check_bind(p.name, &scope, u.loc, me)?;
                            scope.push(ScopeEntry::param(p));
                        }
                        self.lab = Default::default();
                        self.except_val_depth = 0;
                        for s in substs.iter() {
                            self.resolve_arg(s.e, ExpectedArg::Exact(s.arity), &mut scope, &info)?;
                        }
                        if let Some(v) = self.declared_visible.as_mut() {
                            if let Some(prefix) = u.name {
                                v.insert(prefix);
                            }
                            for nm in inst_names {
                                v.insert(nm);
                            }
                        }
                    }
                }
            }
            if let Some((nm, (_, loc))) = pending_rec.into_iter().next() {
                return sem_err(format!("Symbol {} declared in RECURSIVE statement but not defined.", nm), Some(loc), me);
            }
            Ok(())
        })();
        self.declared_visible = prev_vis;
        self.strict_forward = prev_strict_fwd;
        self.except_val_depth = prev_except;
        res?;
        // pass 3: compositional TLA+ SANY level checking (F-52, F-53, F-54)
        self.check_module_levels(&mut info, &level_theorems, &level_instances)?;
        for s in &ast.strings {
            str_id(s);
        }
        Ok(info)
    }

    fn resolve_assume_prove(
        &mut self,
        ap: &'static AssumeProveBody,
        proof: Option<&'static ProofRefs>,
        scope: &mut Scope,
        m: &ModuleInfo,
    ) -> R<()> {
        let mark = scope.len();
        let me = m.name.unwrap();
        for item in &ap.items {
            match item {
                AssumeProveItem::Expr(e) => {
                    self.resolve(e, scope, m)?;
                }
                AssumeProveItem::New { param, set, loc, .. } => {
                    if let Some(s) = set {
                        self.resolve(s, scope, m)?;
                    }
                    self.check_bind(param.name, scope, *loc, me)?;
                    scope.push(ScopeEntry::param(param));
                }
                AssumeProveItem::Nested(nested) => {
                    self.resolve_assume_prove(nested, None, scope, m)?;
                }
            }
        }
        self.resolve(&ap.prove, scope, m)?;
        if let Some(pr) = proof {
            self.resolve_proof_refs(pr, scope, m)?;
        }
        scope.truncate(mark);
        Ok(())
    }

    fn resolve_proof_refs(&mut self, proof: &'static ProofRefs, scope: &mut Scope, m: &ModuleInfo) -> R<()> {
        for expr in &proof.exprs {
            self.resolve(expr, scope, m)?;
        }
        for def_ref in &proof.defs {
            if let E::App { args, .. } = &def_ref.e {
                if args.is_empty() {
                    def_ref.op_arg.set(true);
                }
            }
            self.resolve(def_ref, scope, m)?;
        }
        Ok(())
    }

    fn check_bind(&self, nm: Name, scope: &[ScopeEntry], loc: Loc, me: Name) -> R<()> {
        if name_str(nm).starts_with('$') {
            return Ok(());
        }
        if is_builtin_sym_name(nm, &self.globals) {
            return sem_err(format!("Symbol {} is a built-in operator, and cannot be redefined.", nm), Some(loc), me);
        }
        let vis_hit = self.declared_visible.as_ref().is_some_and(|v| v.contains(&nm));
        if vis_hit || scope.iter().any(|e| e.name == nm) {
            return sem_err(format!("Multiply-defined symbol '{}' in module {}.", nm, me), Some(loc), me);
        }
        Ok(())
    }

    fn push_bound_checked(&self, scope: &mut Scope, b: &Bound, loc: Loc, me: Name) -> R<()> {
        if let Some(ns) = &b.names {
            for &x in ns {
                self.check_bind(x, scope, loc, me)?;
                scope.push(ScopeEntry::bound(x));
            }
        } else if let Some(t) = &b.tuple {
            for &x in t {
                self.check_bind(x, scope, loc, me)?;
                scope.push(ScopeEntry::bound(x));
            }
        }
        Ok(())
    }

    fn resolve_arg(&mut self, a: N, expected: ExpectedArg, scope: &mut Scope, m: &ModuleInfo) -> R<()> {
        let me = m.name.unwrap();
        match expected {
            ExpectedArg::Exact(0) => {
                if matches!(a.e, E::Lambda { .. }) {
                    return sem_err("Expected expression of arity 0, but found LAMBDA operator.".into(), Some(a.loc), me);
                }
                self.resolve(a, scope, m)
            }
            ExpectedArg::Exact(want) => {
                if let E::App { name: anm, args: aa, sel, r, .. } = &a.e {
                    if aa.is_empty() {
                        a.op_arg.set(true);
                        self.resolve(a, scope, m)?;
                        let actual = match r.get() {
                            Res::Local => scope.iter().rev().find(|e| e.name == *anm).map_or(0, |e| e.arity),
                            Res::Decl(d) => if d.is_var { 0 } else { d.arity },
                            Res::Def(d) => d.resolved().params.len(),
                            Res::None => 0,
                        };
                        if actual != want {
                            return sem_err(format!("Expected arity {} but found operator of arity {}.", want, actual), Some(a.loc), me);
                        }
                        return Ok(());
                    } else if let Some(parts) = sel {
                        if parts.last().is_some_and(|p| p.nargs == 0) {
                            a.op_arg.set(true);
                        }
                        return self.resolve(a, scope, m);
                    }
                }
                if let E::Lambda { params, .. } = &a.e {
                    self.resolve(a, scope, m)?;
                    if params.len() != want {
                        return sem_err(format!("Expected arity {} but found operator of arity {}.", want, params.len()), Some(a.loc), me);
                    }
                    return Ok(());
                }
                self.resolve(a, scope, m)?;
                sem_err(format!("Expected arity {} but found operator of arity 0.", want), Some(a.loc), me)
            }
            ExpectedArg::AnyOp => {
                if let E::App { name: anm, args: aa, sel, r, .. } = &a.e {
                    if aa.is_empty() {
                        a.op_arg.set(true);
                        self.resolve(a, scope, m)?;
                        let actual = match r.get() {
                            Res::Local => scope.iter().rev().find(|e| e.name == *anm).map_or(0, |e| e.arity),
                            Res::Decl(d) => if d.is_var { 0 } else { d.arity },
                            Res::Def(d) => d.resolved().params.len(),
                            Res::None => 0,
                        };
                        if actual == 0 {
                            return sem_err("Expected an operator argument of arity >= 1, but found arity 0.".into(), Some(a.loc), me);
                        }
                        return Ok(());
                    } else if let Some(parts) = sel {
                        if parts.last().is_some_and(|p| p.nargs == 0) {
                            a.op_arg.set(true);
                        }
                        return self.resolve(a, scope, m);
                    }
                }
                if let E::Lambda { .. } = &a.e {
                    return self.resolve(a, scope, m);
                }
                self.resolve(a, scope, m)?;
                sem_err("Expected an operator argument of arity >= 1, but found arity 0.".into(), Some(a.loc), me)
            }
        }
    }

    fn resolve_bounds(&mut self, bs: &'static [Bound], scope: &mut Scope, m: &ModuleInfo) -> R<()> {
        for b in bs {
            if let Some(s) = &b.set {
                self.resolve(s, scope, m)?;
            }
        }
        Ok(())
    }

    fn resolve(&mut self, n: N, scope: &mut Scope, m: &ModuleInfo) -> R<()> {
        n.module.set(m.name);
        let mark = scope.len();
        let me = m.name.unwrap();
        // a label names the identifiers bound since the enclosing definition or label (SANY checks this where the
        // label is, so that a selector can supply all of them)
        let mut outer = None;
        for w in &n.wraps {
            if let Wrap::Label(x, ps) = w {
                let bad = if self.lab.1.contains(x) {
                    Some(format!("Duplicate label `{}'.", x))
                } else if let Some(p) = ps.iter().find(|p| !self.lab.0.contains(p)) {
                    Some(format!("Illegal parameter {} of label `{}'.", p, x))
                } else {
                    self.lab.0.iter().find(|b| !ps.contains(b)).map(|b| format!("Label {} must contain formal parameter `{}'.", x, b))
                };
                if let Some(msg) = bad {
                    return sem_err(msg, Some(n.loc), me);
                }
                self.lab.1.push(*x);
                let o = std::mem::take(&mut self.lab);
                outer.get_or_insert(o);
            }
        }
        let lmark = self.lab.0.len();
        match &n.e {
            E::Num(_) | E::Str(..) | E::Bool(_) | E::StepRef | E::AssumeProve => {}
            E::At => {
                if self.except_val_depth == 0 {
                    return sem_err("@ used where its meaning is not defined.".into(), Some(n.loc), me);
                }
            }
            E::App { name: nm, args, sel, r, .. } => {
                let l = n.loc;
                let mut local_callee: Option<(Option<&'static DefNode>, Option<&'static Def>)> = None;
                if let Some(e) = scope.iter_mut().rev().find(|e| e.name == *nm) {
                    if e.is_inst_prefix {
                        return sem_err(format!("Operator name {} is incomplete.", nm), Some(l), me);
                    }
                    if sel.as_ref().is_some_and(|s| s.iter().any(|p| !matches!(p.k, SelK::Name(_)))) {
                        return sem_err(format!("Cannot take subexpression of `{}'.", nm), Some(l), me);
                    }
                    let exact = !(args.is_empty() && n.op_arg.get());
                    if exact && args.len() != e.arity {
                        return sem_err(
                            format!("line {}, col {} to line {}, col {} of module {}\n\nThe operator {} requires {} arguments.", l[0], l[1], l[2], l[3], me, nm, e.arity),
                            Some(l),
                            me,
                        );
                    }
                    local_callee = Some((e.let_def, e.inst_def));
                    e.used = true;
                    r.set(Res::Local);
                    if e.ld.is_some() {
                        n.ld.set(e.ld);
                    }
                } else {
                    // the shortest prefix A!B that is a symbol; what follows it selects a subexpression
                    let find = |x: Name| {
                        let local_hit = if self.strict_forward {
                            match &self.declared_visible {
                                Some(vis) if vis.contains(&x) => m.syms.get(x),
                                Some(_) => None,
                                None => m.syms.get(x),
                            }
                        } else {
                            m.syms.get(x)
                        };
                        local_hit.or_else(|| self.globals.get(x))
                    };
                    let mut found = (find(*nm), &[][..], args.len());
                    if let Some(parts) = sel {
                        let mut pre = String::new();
                        let mut given = 0;
                        for (i, p) in parts.iter().enumerate() {
                            let SelK::Name(x) = p.k else { break };
                            pre = if i == 0 { x.to_string() } else { format!("{}!{}", pre, x) };
                            given += p.nargs;
                            if let Some(s) = find(name(&pre)) {
                                found = (Some(s), &parts[i + 1..], given);
                                break;
                            }
                        }
                    }
                    let (sym, rest, given) = match found {
                        (Some(s), rest, given) => (s, rest, given),
                        _ => {
                            let prefix_vis = !self.strict_forward || self.declared_visible.as_ref().is_some_and(|v| v.contains(nm));
                            if sel.is_none() && m.inst_prefixes.contains(nm) && prefix_vis {
                                return sem_err(format!("Operator name {} is incomplete.", nm), Some(l), me);
                            }
                            return sem_err(format!("Unknown operator: `{}'.", nm), Some(l), me);
                        }
                    };
                    let (want, base) = match sym {
                        Sym::Decl(d) => {
                            r.set(Res::Decl(d));
                            (if d.is_var { 0 } else { d.arity }, None)
                        }
                        Sym::Def(d) => {
                            r.set(Res::Def(d));
                            (d.resolved().params.len(), Some(d))
                        }
                    };
                    // arity check (a bare operator name is fine where an operator argument is expected)
                    let exact = !(args.is_empty() && n.op_arg.get());
                    if given != want && exact {
                        return sem_err(
                            format!("line {}, col {} to line {}, col {} of module {}\n\nThe operator {} requires {} arguments.", l[0], l[1], l[2], l[3], me, nm, want),
                            Some(l),
                            me,
                        );
                    }
                    if !rest.is_empty() {
                        let full = name(&sel_text(sel.as_ref().unwrap()));
                        match base.map_or_else(|| Err(format!("Cannot take subexpression of `{}'.", nm)), |d| sub_def(full, d, rest, exact)) {
                            Ok(d) => r.set(Res::Def(d)),
                            Err(e) => return sem_err(format!("line {}, col {} to line {}, col {} of module {}\n\n{}", l[0], l[1], l[2], l[3], me, e), Some(l), me),
                        }
                    }
                }
                let res = r.get();
                for (i, a) in args.iter().enumerate() {
                    let expected = match res {
                        Res::Def(d) => expected_def_arg(d, i),
                        Res::Decl(_) => ExpectedArg::Exact(0),
                        Res::Local => match local_callee {
                            Some((Some(dn), _)) => ExpectedArg::Exact(dn.params.get(i).map_or(0, |p| p.arity)),
                            Some((_, Some(def))) => expected_def_arg(def, i),
                            _ => ExpectedArg::Exact(0),
                        },
                        Res::None => ExpectedArg::Exact(0),
                    };
                    self.resolve_arg(a, expected, scope, m)?;
                }
            }
            E::Quant { bounds, body, .. } => {
                self.resolve_bounds(bounds, scope, m)?;
                for b in bounds {
                    self.push_bound_checked(scope, b, n.loc, me)?;
                }
                self.lab.0.extend(scope[mark..].iter().map(|e| e.name));
                self.resolve(body, scope, m)?;
            }
            E::SetMap { e, bounds } => {
                self.resolve_bounds(bounds, scope, m)?;
                for b in bounds {
                    self.push_bound_checked(scope, b, n.loc, me)?;
                }
                self.lab.0.extend(scope[mark..].iter().map(|e| e.name));
                self.resolve(e, scope, m)?;
            }
            E::FnDef { bounds, body, recname, is_rec } => {
                self.resolve_bounds(bounds, scope, m)?;
                if let Some(rn) = recname {
                    scope.push(ScopeEntry::rec_fn(*rn));
                }
                let bstart = scope.len();
                for b in bounds {
                    self.push_bound_checked(scope, b, n.loc, me)?;
                }
                self.lab.0.extend(scope[bstart..].iter().map(|e| e.name));
                self.resolve(body, scope, m)?;
                if let Some(rn) = recname {
                    // the innermost entry with that name within this frame
                    let used = scope[mark..].iter().rev().find(|e| e.name == *rn).is_some_and(|e| e.used);
                    is_rec.set(used);
                }
            }
            E::Choose { bound, body } => {
                if let Some(s) = &bound.set {
                    self.resolve(s, scope, m)?;
                }
                self.push_bound_checked(scope, bound, n.loc, me)?;
                self.lab.0.extend(scope[mark..].iter().map(|e| e.name));
                self.resolve(body, scope, m)?;
            }
            E::SetFilter { bound, pred } => {
                if let Some(s) = &bound.set {
                    self.resolve(s, scope, m)?;
                }
                self.push_bound_checked(scope, bound, n.loc, me)?;
                self.lab.0.extend(scope[mark..].iter().map(|e| e.name));
                self.resolve(pred, scope, m)?;
            }
            E::TQuant { names, body } => {
                for &x in names {
                    self.check_bind(x, scope, n.loc, me)?;
                    scope.push(ScopeEntry::bound(x));
                }
                self.lab.0.extend(scope[mark..].iter().map(|e| e.name));
                self.resolve(body, scope, m)?;
            }
            E::Lambda { params, body } => {
                for p in params {
                    self.check_bind(p.name, scope, n.loc, me)?;
                    scope.push(ScopeEntry::param(p));
                }
                self.lab.0.extend(scope[mark..].iter().map(|e| e.name));
                self.resolve(body, scope, m)?;
            }
            E::Let { defs, recs, body } => {
                let mut pending_rec: HashMap<Name, (usize, Loc)> = HashMap::new();
                let mut rec_idx = 0usize;
                let process_recs = |loader: &Loader, up_to: usize, rec_idx: &mut usize, pending_rec: &mut HashMap<Name, (usize, Loc)>, scope: &mut Scope| -> R<()> {
                    while *rec_idx < recs.len() && recs[*rec_idx].0 <= up_to {
                        let (_, r_params, r_loc) = &recs[*rec_idx];
                        for p in r_params {
                            loader.check_bind(p.name, scope, *r_loc, me)?;
                            pending_rec.insert(p.name, (p.arity, *r_loc));
                            let match_def = defs[up_to..].iter().find_map(|ld| match ld {
                                LetDef::Def(dn) if dn.name == p.name && dn.params.len() == p.arity => Some(dn),
                                _ => None,
                            });
                            scope.push(ScopeEntry {
                                name: p.name,
                                used: false,
                                ld: if p.arity == 0 { match_def.map(LocalDef::Let) } else { None },
                                arity: p.arity,
                                let_def: match_def,
                                inst_def: None,
                                is_inst_prefix: false,
                            });
                        }
                        *rec_idx += 1;
                    }
                    Ok(())
                };
                for (idx, d) in defs.iter().enumerate() {
                    process_recs(self, idx, &mut rec_idx, &mut pending_rec, scope)?;
                    match d {
                        LetDef::Def(d) => {
                            let was_rec = if let Some((rec_arity, _)) = pending_rec.remove(&d.name) {
                                if d.params.len() != rec_arity {
                                    return sem_err(
                                        format!("Definition of {} has different arity than its RECURSIVE declaration.", d.name),
                                        Some(d.loc),
                                        me,
                                    );
                                }
                                if let Some(e) = scope[mark..].iter_mut().rev().find(|e| e.name == d.name) {
                                    e.let_def = Some(d);
                                    if d.params.is_empty() {
                                        e.ld = Some(LocalDef::Let(d));
                                    }
                                }
                                true
                            } else {
                                self.check_bind(d.name, scope, d.loc, me)?;
                                false
                            };
                            let s = scope.len();
                            for p in &d.params {
                                if p.name == d.name {
                                    return sem_err(format!("Operator {} already defined or declared.", d.name), Some(d.loc), me);
                                }
                                self.check_bind(p.name, scope, d.loc, me)?;
                                scope.push(ScopeEntry::param(p));
                            }
                            let o = std::mem::take(&mut self.lab);
                            self.resolve(&d.body, scope, m)?;
                            self.lab = o;
                            scope.truncate(s);
                            if !was_rec {
                                scope.push(ScopeEntry {
                                    name: d.name,
                                    used: false,
                                    ld: if d.params.is_empty() { Some(LocalDef::Let(d)) } else { None },
                                    arity: d.params.len(),
                                    let_def: Some(d),
                                    inst_def: None,
                                    is_inst_prefix: false,
                                });
                            }
                        }
                        LetDef::Inst(d) => {
                            if let Some(prefix) = d.name {
                                self.check_bind(prefix, scope, d.loc, me)?;
                            }
                            if d.inst_defs.get().is_none() {
                                let im = match m.submodules.get(&d.module) {
                                    Some(sub) => sub.clone(),
                                    None => self.load(d.module, m.name)?,
                                };
                                let substs = self.build_inst_substs(&im, d.module, &d.substs, d.loc, me)?;
                                self.inst_targets.insert(d as *const InstNode as usize, im.clone());
                                let mut idefs: Vec<&'static Def> = vec![];
                                for (nm, sym) in &im.exports.items {
                                    if let Sym::Def(sd) = sym {
                                        let mut params = d.params.clone();
                                        params.extend(sd.params.iter().cloned());
                                        let dname = match d.name {
                                            Some(p) => name(&format!("{}!{}", p, nm)),
                                            None => *nm,
                                        };
                                        let mut def = Def::new(dname, params, None, me, true, sd.loc);
                                        def.inst = Some(Inst { orig: sd, substs: substs.clone(), nparams: d.params.len(), env_cache: RefCell::new(None) });
                                        idefs.push(leak(def));
                                    }
                                }
                                let _ = d.inst_substs.set(substs);
                                let _ = d.inst_defs.set(idefs);
                            }
                            let s = scope.len();
                            for p in &d.params {
                                if d.name == Some(p.name) {
                                    return sem_err(format!("Operator {} already defined or declared.", p.name), Some(d.loc), me);
                                }
                                self.check_bind(p.name, scope, d.loc, me)?;
                                scope.push(ScopeEntry::param(p));
                            }
                            for x in d.inst_substs.get().unwrap().iter() {
                                self.resolve_arg(x.e, ExpectedArg::Exact(x.arity), scope, m)?;
                            }
                            scope.truncate(s);
                            if let Some(prefix) = d.name {
                                scope.push(ScopeEntry {
                                    name: prefix,
                                    used: false,
                                    ld: None,
                                    arity: 0,
                                    let_def: None,
                                    inst_def: None,
                                    is_inst_prefix: true,
                                });
                            }
                            for def in d.inst_defs.get().unwrap() {
                                scope.push(ScopeEntry {
                                    name: def.name,
                                    used: false,
                                    ld: None,
                                    arity: def.params.len(),
                                    let_def: None,
                                    inst_def: Some(*def),
                                    is_inst_prefix: false,
                                });
                            }
                        }
                    }
                }
                process_recs(self, defs.len(), &mut rec_idx, &mut pending_rec, scope)?;
                if let Some((nm, (_, loc))) = pending_rec.into_iter().next() {
                    return sem_err(format!("Symbol {} declared in RECURSIVE statement but not defined.", nm), Some(loc), me);
                }
                self.resolve(body, scope, m)?;
            }
            E::Case { arms, other } => {
                for (c, e) in arms {
                    self.resolve(c, scope, m)?;
                    self.resolve(e, scope, m)?;
                }
                if let Some(o) = other {
                    self.resolve(o, scope, m)?;
                }
            }
            E::Rec(fields, _) | E::RecSet(fields) => {
                for (_, e) in fields {
                    self.resolve(e, scope, m)?;
                }
            }
            E::Except { base, updates } => {
                self.resolve(base, scope, m)?;
                for (path, val) in updates {
                    for p in path {
                        self.resolve(p, scope, m)?;
                    }
                    self.except_val_depth += 1;
                    let r = self.resolve(val, scope, m);
                    self.except_val_depth -= 1;
                    r?;
                }
            }
            E::FnApp { f, args } => {
                self.resolve(f, scope, m)?;
                for a in args {
                    self.resolve(a, scope, m)?;
                }
            }
            E::Dot { e, .. } => self.resolve(e, scope, m)?,
            E::Op(_, a) => {
                for x in a {
                    self.resolve(x, scope, m)?;
                }
            }
        }
        scope.truncate(mark);
        match outer {
            Some(o) => self.lab = o,
            None => self.lab.0.truncate(lmark),
        }
        Ok(())
    }

    /// Compositional TLA+ SANY level checking (F-52, F-53, F-54).
    fn check_module_levels(
        &self,
        info: &mut ModuleInfo,
        level_theorems: &[(N, Option<&'static AssumeProveBody>)],
        level_instances: &[LevelInst],
    ) -> R<()> {
        let me = info.name.unwrap();
        // Seed initial monotone signatures for every own definition in this module.
        for &d in &info.own_defs {
            *d.level_sig.borrow_mut() = Some(OpLevelSig::init(d.params.len()));
        }
        // Phase A: monotone fixed-point convergence of OpLevelSig and decl_max_level across own_defs.
        let max_iters = info.own_defs.len() + 12;
        for _ in 0..max_iters {
            let mut changed = false;
            for &d in &info.own_defs {
                let Some(body) = d.body.get() else { continue };
                let mut ctx = LevelChecker {
                    loader: self,
                    me,
                    emit_errors: false,
                    max_param: vec![3; d.params.len()],
                    outer_constraints: vec![],
                    ho_calls: vec![],
                    local_env: d
                        .params
                        .iter()
                        .enumerate()
                        .map(|(idx, p)| (p.name, LocalLvl::Param { idx, arity: p.arity }))
                        .collect(),
                    except_at: vec![],
                    decl_max: Some(&mut info.decl_max_level),
                    converging_mod: Some(me),
                };
                let el = ctx.check_expr(body, 3)?;
                let mut new_sig = OpLevelSig {
                    base_level: el.level,
                    max_param: ctx.max_param,
                    weight: (0..d.params.len()).map(|i| el.params.contains(&i)).collect(),
                    ho_calls: ctx.ho_calls,
                };
                new_sig.ho_calls.dedup();
                let mut slot = d.level_sig.borrow_mut();
                if let Some(cur) = slot.as_mut() {
                    if cur.join_from(&new_sig) {
                        changed = true;
                    }
                } else {
                    *slot = Some(new_sig);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        // Phase B: strict validation pass with converged signatures.
        for &d in &info.own_defs {
            let Some(body) = d.body.get() else { continue };
            let mut ctx = LevelChecker {
                loader: self,
                me,
                emit_errors: true,
                max_param: vec![3; d.params.len()],
                outer_constraints: vec![],
                ho_calls: vec![],
                local_env: d
                    .params
                    .iter()
                    .enumerate()
                    .map(|(idx, p)| (p.name, LocalLvl::Param { idx, arity: p.arity }))
                    .collect(),
                except_at: vec![],
                decl_max: None,
                converging_mod: None,
            };
            ctx.check_expr(body, 3)?;
        }
        // Check all ASSUME / ASSUMPTION / AXIOM statements declared in this module (F-52: must be Level 0).
        for &a in &info.assumes {
            if a.module != me {
                continue;
            }
            let mut ctx = LevelChecker {
                loader: self,
                me,
                emit_errors: true,
                max_param: vec![],
                outer_constraints: vec![],
                ho_calls: vec![],
                local_env: vec![],
                except_at: vec![],
                decl_max: None,
                converging_mod: None,
            };
            let el = ctx.check_expr(a.e, 3)?;
            if el.level > 0 {
                let l = a.e.loc;
                return sem_err(
                    format!(
                        "line {}, col {} to line {}, col {} of module {}\n\nLevel error: assumptions must be level 0 (Constant), \nbut this one has level {}.",
                        l[0], l[1], l[2], l[3], me, el.level
                    ),
                    Some(l),
                    me,
                );
            }
        }
        // Check unnamed theorems and ASSUME ... PROVE ... theorems.
        for &(e, ap) in level_theorems {
            let mut ctx = LevelChecker {
                loader: self,
                me,
                emit_errors: true,
                max_param: vec![],
                outer_constraints: vec![],
                ho_calls: vec![],
                local_env: vec![],
                except_at: vec![],
                decl_max: None,
                converging_mod: None,
            };
            if let Some(ap_body) = ap {
                ctx.check_assume_prove(ap_body)?;
            } else {
                ctx.check_expr(e, 3)?;
            }
        }
        // Check top-level INSTANCE ... WITH substitutions (F-48 / F-53 / F-54).
        for (u, substs, target_mod) in level_instances {
            let mut ctx = LevelChecker {
                loader: self,
                me,
                emit_errors: true,
                max_param: vec![3; u.params.len()],
                outer_constraints: vec![],
                ho_calls: vec![],
                local_env: u
                    .params
                    .iter()
                    .enumerate()
                    .map(|(idx, p)| (p.name, LocalLvl::Param { idx, arity: p.arity }))
                    .collect(),
                except_at: vec![],
                decl_max: None,
                converging_mod: None,
            };
            ctx.check_inst_substs(substs, target_mod, u.loc)?;
        }
        Ok(())
    }

    fn sig_of_def(&self, d0: &'static Def, converging_mod: Option<Name>) -> OpLevelSig {
        let d = d0.resolved_chain();
        if d.builtin.get().is_some() {
            let max_p = if matches!(name_str(d.module).as_ref(), "TLC" | "TLCExt" | "_Possible") { 3 } else { 2 };
            return OpLevelSig {
                base_level: 0,
                max_param: vec![max_p; d.params.len()],
                weight: vec![true; d.params.len()],
                ho_calls: vec![],
            };
        }
        if let Some(sig) = d.level_sig.borrow().clone() {
            return sig;
        }
        if let Some(inst) = &d.inst {
            let orig_sig = self.sig_of_def(inst.orig, converging_mod);
            let mut base_level = orig_sig.base_level;
            let mut max_param = vec![3; inst.nparams];
            max_param.extend_from_slice(&orig_sig.max_param);
            let mut weight = vec![false; inst.nparams];
            weight.extend_from_slice(&orig_sig.weight);
            let mut ho_calls: Vec<HoCall> = orig_sig
                .ho_calls
                .iter()
                .map(|hc| HoCall {
                    param_idx: hc.param_idx + inst.nparams,
                    arg_specs: hc
                        .arg_specs
                        .iter()
                        .map(|(l, ps)| (*l, ps.iter().map(|p| p + inst.nparams).collect()))
                        .collect(),
                    max_result: hc.max_result,
                })
                .collect();
            let refs = decl_refs(inst.orig);
            let refs = refs.borrow().clone();
            let target_decl_max: Option<&HashMap<Name, i8>> = self
                .modules
                .get(&inst.orig.module)
                .map(|m| &m.decl_max_level);
            for s in inst.substs.iter() {
                if s.arity == 0 && refs.contains(&s.name) {
                    let is_var = self
                        .modules
                        .get(&inst.orig.module)
                        .is_some_and(|m| m.vars.iter().any(|v| v.name == s.name));
                    let max_s = if is_var {
                        1
                    } else {
                        target_decl_max.and_then(|m| m.get(&s.name).copied()).unwrap_or(3)
                    };
                    let mut ctx = LevelChecker {
                        loader: self,
                        me: d.module,
                        emit_errors: false,
                        max_param: vec![3; inst.nparams],
                        outer_constraints: vec![],
                        ho_calls: vec![],
                        local_env: d.params[..inst.nparams]
                            .iter()
                            .enumerate()
                            .map(|(idx, p)| (p.name, LocalLvl::Param { idx, arity: p.arity }))
                            .collect(),
                        except_at: vec![],
                        decl_max: None,
                        converging_mod,
                    };
                    if let Ok(el) = ctx.check_expr(s.e, max_s) {
                        base_level = base_level.max(el.level);
                        for &pi in &el.params {
                            if pi < inst.nparams {
                                weight[pi] = true;
                                max_param[pi] = max_param[pi].min(max_s);
                            }
                        }
                        for (mp, &cm) in max_param.iter_mut().zip(ctx.max_param.iter()).take(inst.nparams) {
                            *mp = (*mp).min(cm);
                        }
                        for hc in ctx.ho_calls {
                            if !ho_calls.contains(&hc) {
                                ho_calls.push(hc);
                            }
                        }
                    }
                }
            }
            let sig = OpLevelSig { base_level, max_param, weight, ho_calls };
            if converging_mod != Some(d.module) && converging_mod != Some(inst.orig.module) {
                *d.level_sig.borrow_mut() = Some(sig.clone());
            }
            return sig;
        }
        if let Some(body) = d.body.get() {
            // Sub-definition (e.g. from selector `F!1`) or named ASSUME def: compute lazily with recursion guard.
            *d.level_sig.borrow_mut() = Some(OpLevelSig::init(d.params.len()));
            let mut ctx = LevelChecker {
                loader: self,
                me: d.module,
                emit_errors: false,
                max_param: vec![3; d.params.len()],
                outer_constraints: vec![],
                ho_calls: vec![],
                local_env: d
                    .params
                    .iter()
                    .enumerate()
                    .map(|(idx, p)| (p.name, LocalLvl::Param { idx, arity: p.arity }))
                    .collect(),
                except_at: vec![],
                decl_max: None,
                converging_mod,
            };
            let sig = match ctx.check_expr(body, 3) {
                Ok(el) => OpLevelSig {
                    base_level: el.level,
                    max_param: ctx.max_param,
                    weight: (0..d.params.len()).map(|i| el.params.contains(&i)).collect(),
                    ho_calls: ctx.ho_calls,
                },
                Err(_) => OpLevelSig::init(d.params.len()),
            };
            if converging_mod != Some(d.module) {
                *d.level_sig.borrow_mut() = Some(sig.clone());
            } else {
                *d.level_sig.borrow_mut() = None;
            }
            return sig;
        }
        OpLevelSig::init(d.params.len())
    }
}

#[derive(Clone, Debug)]
struct ExprLvl {
    level: i8,
    params: Vec<usize>,
    outer_params: Vec<usize>,
    decls: Vec<Name>,
}

impl ExprLvl {
    fn const0() -> Self {
        ExprLvl { level: 0, params: vec![], outer_params: vec![], decls: vec![] }
    }
    fn fixed(level: i8) -> Self {
        ExprLvl { level, params: vec![], outer_params: vec![], decls: vec![] }
    }
    fn merge(&mut self, other: &ExprLvl) {
        if other.level > self.level {
            self.level = other.level;
        }
        for &p in &other.params {
            if !self.params.contains(&p) {
                self.params.push(p);
            }
        }
        for &op in &other.outer_params {
            if !self.outer_params.contains(&op) {
                self.outer_params.push(op);
            }
        }
        for &d in &other.decls {
            if !self.decls.contains(&d) {
                self.decls.push(d);
            }
        }
    }
}

#[derive(Clone)]
enum LocalLvl {
    Param { idx: usize, arity: usize },
    OuterParam { outer_idx: usize, arity: usize },
    Bound(i8),
    LetDef { sig: OpLevelSig, outer_params: Vec<usize>, outer_decls: Vec<Name> },
    InstDef(&'static Def),
}

struct LevelChecker<'a> {
    loader: &'a Loader,
    me: Name,
    emit_errors: bool,
    max_param: Vec<i8>,
    outer_constraints: Vec<(usize, i8)>,
    ho_calls: Vec<HoCall>,
    local_env: Vec<(Name, LocalLvl)>,
    except_at: Vec<ExprLvl>,
    decl_max: Option<&'a mut HashMap<Name, i8>>,
    converging_mod: Option<Name>,
}

fn is_syntactic_k(mut n: N, k: K) -> bool {
    loop {
        match &n.e {
            E::Op(k2, _) => return *k2 == k,
            E::Let { body, .. } => n = body,
            _ => return false,
        }
    }
}

fn op_label(k: K) -> &'static str {
    match k {
        K::And => "/\\",
        K::Or => "\\/",
        K::Not => "~",
        K::Imp => "=>",
        K::Eqv => "<=>",
        K::Eq => "=",
        K::Ne => "/=",
        K::In => "\\in",
        K::NotIn => "\\notin",
        K::Subseteq => "\\subseteq",
        K::Cup => "\\cup",
        K::Cap => "\\cap",
        K::Diff => "\\",
        K::Powerset => "SUBSET",
        K::BigUnion => "UNION",
        K::Domain => "DOMAIN",
        K::Prime => "'",
        K::Enabled => "ENABLED",
        K::Unchanged => "UNCHANGED",
        K::Cross => "\\X",
        K::If => "IF",
        K::SetEnum => "{...}",
        K::FnSet => "[S -> T]",
        K::Tuple => "<<...>>",
        K::BoxAct => "[A]_v",
        K::AngleAct => "<<A>>_v",
        K::Always => "[]",
        K::Eventually => "<>",
        K::LeadsTo => "~>",
        K::Guarantee => "-+->",
        K::Wf => "WF_",
        K::Sf => "SF_",
        K::Cdot => "\\cdot",
    }
}

impl<'a> LevelChecker<'a> {
    fn lvl_err<T>(&self, loc: Loc, detail: String) -> R<T> {
        sem_err(
            format!("line {}, col {} to line {}, col {} of module {}\n\n{}", loc[0], loc[1], loc[2], loc[3], self.me, detail),
            Some(loc),
            self.me,
        )
    }

    fn constrain(&mut self, el: &ExprLvl, max_lvl: i8, loc: Loc, what: &str) -> R<()> {
        if self.emit_errors && el.level > max_lvl {
            return self.lvl_err(
                loc,
                format!("Level error in applying operator {}: operand has level {}, maximum allowed is {}.", what, el.level, max_lvl),
            );
        }
        for &pi in &el.params {
            if pi < self.max_param.len() {
                self.max_param[pi] = self.max_param[pi].min(max_lvl);
            }
        }
        for &opi in &el.outer_params {
            self.outer_constraints.push((opi, max_lvl));
        }
        if let Some(dm) = self.decl_max.as_deref_mut() {
            for &dn in &el.decls {
                let entry = dm.entry(dn).or_insert(3);
                if max_lvl < *entry {
                    *entry = max_lvl;
                }
            }
        }
        Ok(())
    }

    fn push_bound_names(&mut self, b: &Bound, lvl: i8) {
        if let Some(ns) = &b.names {
            for &x in ns {
                self.local_env.push((x, LocalLvl::Bound(lvl)));
            }
        }
        if let Some(t) = &b.tuple {
            for &x in t {
                self.local_env.push((x, LocalLvl::Bound(lvl)));
            }
        }
    }

    fn check_assume_prove(&mut self, ap: &'static AssumeProveBody) -> R<()> {
        let mark = self.local_env.len();
        for item in &ap.items {
            match item {
                AssumeProveItem::Expr(e) => {
                    self.check_expr(e, 3)?;
                }
                AssumeProveItem::New { param, set, level, .. } => {
                    if let Some(s) = set {
                        let sl = self.check_expr(s, 2)?;
                        self.constrain(&sl, 2, s.loc, "NEW domain")?;
                    }
                    self.local_env.push((param.name, LocalLvl::Bound(*level)));
                }
                AssumeProveItem::Nested(nested) => {
                    self.check_assume_prove(nested)?;
                }
            }
        }
        self.check_expr(&ap.prove, 3)?;
        self.local_env.truncate(mark);
        Ok(())
    }

    fn check_inst_substs(&mut self, substs: &[InstSubst], target_mod: &ModuleInfo, loc: Loc) -> R<()> {
        for s in substs {
            if s.arity > 0 {
                if let E::Lambda { params, body } = &s.e.e {
                    let _ = self.compute_lambda_sig(params, body, self.emit_errors)?;
                }
                continue;
            }
            let is_var = target_mod.vars.iter().any(|v| v.name == s.name);
            let max_lvl = if is_var {
                1
            } else {
                target_mod.decl_max_level.get(&s.name).copied().unwrap_or(3)
            };
            let el = self.check_expr(s.e, max_lvl)?;
            if self.emit_errors && el.level > max_lvl {
                return self.lvl_err(
                    loc,
                    format!(
                        "Level error in instantiating module: substitution for {} has level {}, maximum allowed is {}.",
                        s.name, el.level, max_lvl
                    ),
                );
            }
            self.constrain(&el, max_lvl, s.e.loc, &name_str(s.name))?;
        }
        Ok(())
    }

    fn compute_lambda_sig(&mut self, params: &[Param], body: N, emit: bool) -> R<(OpLevelSig, Vec<usize>, Vec<Name>)> {
        let mut inner_env: Vec<(Name, LocalLvl)> = Vec::with_capacity(self.local_env.len() + params.len());
        for (nm, lv) in &self.local_env {
            match lv {
                LocalLvl::Param { idx, arity } => {
                    inner_env.push((*nm, LocalLvl::OuterParam { outer_idx: *idx, arity: *arity }));
                }
                other => inner_env.push((*nm, other.clone())),
            }
        }
        for (idx, p) in params.iter().enumerate() {
            inner_env.push((p.name, LocalLvl::Param { idx, arity: p.arity }));
        }
        let mut sub = LevelChecker {
            loader: self.loader,
            me: self.me,
            emit_errors: emit,
            max_param: vec![3; params.len()],
            outer_constraints: vec![],
            ho_calls: vec![],
            local_env: inner_env,
            except_at: self.except_at.clone(),
            decl_max: None,
            converging_mod: self.converging_mod,
        };
        let el = sub.check_expr(body, 3)?;
        for (opi, lim) in sub.outer_constraints {
            if opi < self.max_param.len() {
                self.max_param[opi] = self.max_param[opi].min(lim);
            }
        }
        let sig = OpLevelSig {
            base_level: el.level,
            max_param: sub.max_param,
            weight: (0..params.len()).map(|i| el.params.contains(&i)).collect(),
            ho_calls: sub.ho_calls,
        };
        Ok((sig, el.outer_params, el.decls))
    }

    fn op_arg_sig(&mut self, arg: N) -> R<(OpLevelSig, Option<usize>)> {
        if let E::Lambda { params, body } = &arg.e {
            let (sig, _, _) = self.compute_lambda_sig(params, body, self.emit_errors)?;
            return Ok((sig, None));
        }
        if let E::App { name, args, r, .. } = &arg.e {
            if args.is_empty() && arg.op_arg.get() {
                match r.get() {
                    Res::Def(d) => return Ok((self.loader.sig_of_def(d, self.converging_mod), None)),
                    Res::Decl(d) => {
                        let ar = if d.is_var { 0 } else { d.arity };
                        return Ok((
                            OpLevelSig { base_level: if d.is_var { 1 } else { 0 }, max_param: vec![2; ar], weight: vec![true; ar], ho_calls: vec![] },
                            None,
                        ));
                    }
                    Res::Local => {
                        if let Some((_, lv)) = self.local_env.iter().rev().find(|(nm, _)| *nm == *name) {
                            match lv {
                                LocalLvl::Param { idx, arity } => return Ok((OpLevelSig::init(*arity), Some(*idx))),
                                LocalLvl::OuterParam { arity, .. } => return Ok((OpLevelSig::init(*arity), None)),
                                LocalLvl::LetDef { sig, .. } => return Ok((sig.clone(), None)),
                                LocalLvl::InstDef(d) => return Ok((self.loader.sig_of_def(d, self.converging_mod), None)),
                                LocalLvl::Bound(l) => return Ok((OpLevelSig { base_level: *l, max_param: vec![], weight: vec![], ho_calls: vec![] }, None)),
                            }
                        }
                    }
                    Res::None => {}
                }
            }
        }
        Ok((OpLevelSig::init(0), None))
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_sig(
        &mut self,
        sig: &OpLevelSig,
        expected_ho: &dyn Fn(usize) -> bool,
        args: &'static [Node],
        max_allowed: i8,
        loc: Loc,
        callee_name: &str,
        outer_params: &[usize],
        outer_decls: &[Name],
    ) -> R<ExprLvl> {
        let mut out = ExprLvl {
            level: sig.base_level,
            params: outer_params.to_vec(),
            outer_params: vec![],
            decls: outer_decls.to_vec(),
        };
        let mut arg_lvls: Vec<Option<ExprLvl>> = vec![None; args.len()];
        let mut arg_op_sigs: Vec<Option<(OpLevelSig, Option<usize>)>> = vec![None; args.len()];
        for (i, a) in args.iter().enumerate() {
            if expected_ho(i) {
                let (osig, outer_op_param) = self.op_arg_sig(a)?;
                if osig.base_level > out.level {
                    out.level = osig.base_level;
                }
                arg_op_sigs[i] = Some((osig, outer_op_param));
            } else {
                let mp = sig.max_param.get(i).copied().unwrap_or(3);
                let wt = sig.weight.get(i).copied().unwrap_or(false);
                let child_max = if wt { max_allowed.min(mp) } else { mp };
                let al = self.check_expr(a, child_max)?;
                self.constrain(&al, mp, a.loc, callee_name)?;
                if wt {
                    out.merge(&al);
                }
                arg_lvls[i] = Some(al);
            }
        }
        for hc in &sig.ho_calls {
            let Some(Some((op_sig, outer_op_param))) = arg_op_sigs.get(hc.param_idx) else {
                continue;
            };
            let effective_max_res = hc.max_result.min(max_allowed);
            if self.emit_errors && op_sig.base_level > effective_max_res {
                return self.lvl_err(
                    loc,
                    format!(
                        "Level error in applying operator {}: operator argument has level {}, maximum allowed is {}.",
                        callee_name, op_sig.base_level, effective_max_res
                    ),
                );
            }
            if op_sig.base_level > out.level {
                out.level = op_sig.base_level;
            }
            if let Some(outer_pi) = outer_op_param {
                let mut mapped_specs = Vec::with_capacity(hc.arg_specs.len());
                for (base_l, dep_ps) in &hc.arg_specs {
                    let mut lvl = *base_l;
                    let mut deps = vec![];
                    for &dp in dep_ps {
                        if let Some(Some(al)) = arg_lvls.get(dp) {
                            lvl = lvl.max(al.level);
                            for &p in &al.params {
                                if !deps.contains(&p) {
                                    deps.push(p);
                                }
                            }
                        }
                    }
                    mapped_specs.push((lvl, deps));
                }
                let propagated = HoCall { param_idx: *outer_pi, arg_specs: mapped_specs, max_result: effective_max_res };
                if !self.ho_calls.contains(&propagated) {
                    self.ho_calls.push(propagated);
                }
            }
            for (j, (base_l, dep_ps)) in hc.arg_specs.iter().enumerate() {
                let mut call_al = ExprLvl::fixed(*base_l);
                for &dp in dep_ps {
                    if let Some(Some(al)) = arg_lvls.get(dp) {
                        call_al.merge(al);
                    }
                }
                let op_mp = op_sig.max_param.get(j).copied().unwrap_or(3);
                self.constrain(&call_al, op_mp, loc, callee_name)?;
                if op_sig.weight.get(j).copied().unwrap_or(false) {
                    if self.emit_errors && call_al.level > effective_max_res {
                        return self.lvl_err(
                            loc,
                            format!(
                                "Level error in applying operator {}: operand has level {}, maximum allowed is {}.",
                                callee_name, call_al.level, effective_max_res
                            ),
                        );
                    }
                    out.merge(&call_al);
                }
            }
        }
        if max_allowed < 3 {
            for &pi in outer_params {
                if pi < self.max_param.len() {
                    self.max_param[pi] = self.max_param[pi].min(max_allowed);
                }
            }
            if let Some(dm) = self.decl_max.as_deref_mut() {
                for &dn in outer_decls {
                    let entry = dm.entry(dn).or_insert(3);
                    if max_allowed < *entry {
                        *entry = max_allowed;
                    }
                }
            }
        }
        Ok(out)
    }

    fn check_expr(&mut self, n: N, max_allowed: i8) -> R<ExprLvl> {
        match &n.e {
            E::Num(_) | E::Str(..) | E::Bool(_) | E::StepRef | E::AssumeProve => Ok(ExprLvl::const0()),
            E::At => Ok(self.except_at.last().cloned().unwrap_or_else(ExprLvl::const0)),
            E::Op(k, args) => match k {
                K::Prime => {
                    let a0 = self.check_expr(&args[0], 1)?;
                    self.constrain(&a0, 1, n.loc, "'")?;
                    Ok(ExprLvl::fixed(2))
                }
                K::Unchanged => {
                    let a0 = self.check_expr(&args[0], 1)?;
                    self.constrain(&a0, 1, n.loc, "UNCHANGED")?;
                    Ok(ExprLvl::fixed(2))
                }
                K::BoxAct | K::AngleAct => {
                    let a0 = self.check_expr(&args[0], 2)?;
                    let a1 = self.check_expr(&args[1], 1)?;
                    self.constrain(&a0, 2, n.loc, op_label(*k))?;
                    self.constrain(&a1, 1, n.loc, op_label(*k))?;
                    Ok(ExprLvl::fixed(2))
                }
                K::Enabled => {
                    let a0 = self.check_expr(&args[0], 2)?;
                    self.constrain(&a0, 2, n.loc, "ENABLED")?;
                    Ok(ExprLvl::fixed(1))
                }
                K::Cdot => {
                    let a0 = self.check_expr(&args[0], 2)?;
                    let a1 = self.check_expr(&args[1], 2)?;
                    self.constrain(&a0, 2, n.loc, "\\cdot")?;
                    self.constrain(&a1, 2, n.loc, "\\cdot")?;
                    Ok(ExprLvl::fixed(2))
                }
                K::Always => {
                    let a0 = self.check_expr(&args[0], 3)?;
                    if self.emit_errors && a0.level == 2 && !is_syntactic_k(&args[0], K::BoxAct) {
                        return self.lvl_err(n.loc, "[] followed by action not of form [A]_v.".into());
                    }
                    Ok(ExprLvl::fixed(3))
                }
                K::Eventually => {
                    let a0 = self.check_expr(&args[0], 3)?;
                    if self.emit_errors && a0.level == 2 && !is_syntactic_k(&args[0], K::AngleAct) {
                        return self.lvl_err(n.loc, "<> followed by action not of form <<A>>_v.".into());
                    }
                    Ok(ExprLvl::fixed(3))
                }
                K::LeadsTo | K::Guarantee => {
                    for arg in args {
                        let a = self.check_expr(arg, 3)?;
                        if self.emit_errors && a.level == 2 {
                            return self.lvl_err(arg.loc, "Action used where only temporal formula or state predicate allowed.".into());
                        }
                    }
                    Ok(ExprLvl::fixed(3))
                }
                K::Wf | K::Sf => {
                    let v = self.check_expr(&args[0], 1)?;
                    let act = self.check_expr(&args[1], 2)?;
                    self.constrain(&v, 1, n.loc, op_label(*k))?;
                    self.constrain(&act, 2, n.loc, op_label(*k))?;
                    Ok(ExprLvl::fixed(3))
                }
                K::And | K::Or | K::Imp | K::Eqv => {
                    let mut out = ExprLvl::const0();
                    let mut has_action = false;
                    let mut has_temporal = false;
                    for arg in args {
                        let a = self.check_expr(arg, max_allowed)?;
                        if a.level == 2 {
                            has_action = true;
                        } else if a.level == 3 {
                            has_temporal = true;
                        }
                        out.merge(&a);
                    }
                    if self.emit_errors && has_action && has_temporal {
                        return self.lvl_err(n.loc, format!("{} has both temporal formula and action as arguments.", op_label(*k)));
                    }
                    Ok(out)
                }
                K::Not | K::If => {
                    let mut out = ExprLvl::const0();
                    for arg in args {
                        let a = self.check_expr(arg, max_allowed)?;
                        out.merge(&a);
                    }
                    Ok(out)
                }
                K::Eq
                | K::Ne
                | K::In
                | K::NotIn
                | K::Subseteq
                | K::Cup
                | K::Cap
                | K::Diff
                | K::Powerset
                | K::BigUnion
                | K::Domain
                | K::Cross
                | K::SetEnum
                | K::FnSet
                | K::Tuple => {
                    let lim = max_allowed.min(2);
                    let mut out = ExprLvl::const0();
                    for arg in args {
                        let a = self.check_expr(arg, lim)?;
                        self.constrain(&a, 2, n.loc, op_label(*k))?;
                        out.merge(&a);
                    }
                    Ok(out)
                }
            },
            E::Case { arms, other } => {
                let mut out = ExprLvl::const0();
                for (c, e) in arms {
                    let cl = self.check_expr(c, max_allowed)?;
                    let el = self.check_expr(e, max_allowed)?;
                    out.merge(&cl);
                    out.merge(&el);
                }
                if let Some(o) = other {
                    let ol = self.check_expr(o, max_allowed)?;
                    out.merge(&ol);
                }
                Ok(out)
            }
            E::Rec(fields, _) => {
                let mut out = ExprLvl::const0();
                for (_, e) in fields {
                    let el = self.check_expr(e, max_allowed)?;
                    out.merge(&el);
                }
                Ok(out)
            }
            E::RecSet(fields) => {
                let lim = max_allowed.min(2);
                let mut out = ExprLvl::const0();
                for (_, e) in fields {
                    let el = self.check_expr(e, lim)?;
                    self.constrain(&el, 2, n.loc, "record set")?;
                    out.merge(&el);
                }
                Ok(out)
            }
            E::FnDef { bounds, body, recname, .. } => {
                let lim = max_allowed.min(2);
                let mut out = ExprLvl::const0();
                for b in bounds {
                    if let Some(s) = &b.set {
                        let sl = self.check_expr(s, lim)?;
                        self.constrain(&sl, 2, n.loc, "function domain")?;
                        out.merge(&sl);
                    }
                }
                let mark = self.local_env.len();
                if let Some(rn) = recname {
                    self.local_env.push((*rn, LocalLvl::Bound(0)));
                }
                for b in bounds {
                    self.push_bound_names(b, 0);
                }
                let bl = self.check_expr(body, max_allowed)?;
                self.local_env.truncate(mark);
                out.merge(&bl);
                Ok(out)
            }
            E::FnApp { f, args } => {
                let lim = max_allowed.min(2);
                let mut out = self.check_expr(f, lim)?;
                self.constrain(&out, 2, n.loc, "function application")?;
                for a in args {
                    let al = self.check_expr(a, lim)?;
                    self.constrain(&al, 2, n.loc, "function application")?;
                    out.merge(&al);
                }
                Ok(out)
            }
            E::Dot { e, .. } => {
                let lim = max_allowed.min(2);
                let el = self.check_expr(e, lim)?;
                self.constrain(&el, 2, n.loc, ".")?;
                Ok(el)
            }
            E::Except { base, updates } => {
                let lim = max_allowed.min(2);
                let base_l = self.check_expr(base, lim)?;
                self.constrain(&base_l, 2, n.loc, "EXCEPT")?;
                let mut out = base_l.clone();
                for (path, val) in updates {
                    for p in path {
                        let pl = self.check_expr(p, lim)?;
                        self.constrain(&pl, 2, n.loc, "EXCEPT")?;
                        out.merge(&pl);
                    }
                    self.except_at.push(base_l.clone());
                    let vl = self.check_expr(val, lim);
                    self.except_at.pop();
                    let vl = vl?;
                    self.constrain(&vl, 2, n.loc, "EXCEPT")?;
                    out.merge(&vl);
                }
                Ok(out)
            }
            E::SetFilter { bound, pred } => {
                let lim = max_allowed.min(2);
                let mut out = ExprLvl::const0();
                if let Some(s) = &bound.set {
                    let sl = self.check_expr(s, lim)?;
                    self.constrain(&sl, 2, n.loc, "set filter")?;
                    out.merge(&sl);
                }
                let mark = self.local_env.len();
                self.push_bound_names(bound, 0);
                let pl = self.check_expr(pred, lim)?;
                self.local_env.truncate(mark);
                self.constrain(&pl, 2, n.loc, "set filter")?;
                out.merge(&pl);
                Ok(out)
            }
            E::SetMap { e, bounds } => {
                let lim = max_allowed.min(2);
                let mut out = ExprLvl::const0();
                for b in bounds {
                    if let Some(s) = &b.set {
                        let sl = self.check_expr(s, lim)?;
                        self.constrain(&sl, 2, n.loc, "set map")?;
                        out.merge(&sl);
                    }
                }
                let mark = self.local_env.len();
                for b in bounds {
                    self.push_bound_names(b, 0);
                }
                let el = self.check_expr(e, lim)?;
                self.local_env.truncate(mark);
                self.constrain(&el, 2, n.loc, "set map")?;
                out.merge(&el);
                Ok(out)
            }
            E::Choose { bound, body } => {
                let lim = max_allowed.min(2);
                let mut out = ExprLvl::const0();
                if let Some(s) = &bound.set {
                    let sl = self.check_expr(s, lim)?;
                    self.constrain(&sl, 2, n.loc, "CHOOSE")?;
                    out.merge(&sl);
                }
                let mark = self.local_env.len();
                self.push_bound_names(bound, 0);
                let bl = self.check_expr(body, lim)?;
                self.local_env.truncate(mark);
                self.constrain(&bl, 2, n.loc, "CHOOSE")?;
                out.merge(&bl);
                Ok(out)
            }
            E::Quant { bounds, body, .. } => {
                let lim = max_allowed.min(2);
                let mut doms: Vec<(ExprLvl, Loc)> = vec![];
                let mut out = ExprLvl::const0();
                for b in bounds {
                    if let Some(s) = &b.set {
                        let sl = self.check_expr(s, lim)?;
                        self.constrain(&sl, 2, n.loc, "quantifier domain")?;
                        out.merge(&sl);
                        doms.push((sl, s.loc));
                    }
                }
                let mark = self.local_env.len();
                for b in bounds {
                    self.push_bound_names(b, 0);
                }
                let bl = self.check_expr(body, max_allowed)?;
                self.local_env.truncate(mark);
                if bl.level == 3 {
                    for (dl, dloc) in &doms {
                        if self.emit_errors && dl.level > 1 {
                            return self.lvl_err(*dloc, "Action-level domain with temporal body.".into());
                        }
                        self.constrain(dl, 1, *dloc, "quantifier domain with temporal body")?;
                    }
                }
                out.merge(&bl);
                Ok(out)
            }
            E::TQuant { names, body } => {
                let mark = self.local_env.len();
                for &x in names {
                    self.local_env.push((x, LocalLvl::Bound(1)));
                }
                let _ = self.check_expr(body, 3)?;
                self.local_env.truncate(mark);
                Ok(ExprLvl::fixed(3))
            }
            E::Lambda { params, body } => {
                let (sig, _, _) = self.compute_lambda_sig(params, body, self.emit_errors)?;
                Ok(ExprLvl::fixed(sig.base_level))
            }
            E::Let { defs, body, .. } => {
                let mark = self.local_env.len();
                let mut let_def_indices: Vec<(usize, &'static DefNode)> = vec![];
                for d in defs.iter() {
                    match d {
                        LetDef::Def(dn) => {
                            let env_pos = self.local_env.len();
                            self.local_env.push((
                                dn.name,
                                LocalLvl::LetDef {
                                    sig: OpLevelSig::init(dn.params.len()),
                                    outer_params: vec![],
                                    outer_decls: vec![],
                                },
                            ));
                            let_def_indices.push((env_pos, dn));
                        }
                        LetDef::Inst(inst) => {
                            if let Some(idefs) = inst.inst_defs.get() {
                                for &def in idefs {
                                    self.local_env.push((def.name, LocalLvl::InstDef(def)));
                                }
                            }
                        }
                    }
                }
                if !let_def_indices.is_empty() {
                    let max_let_iters = let_def_indices.len() + 6;
                    for _ in 0..max_let_iters {
                        let mut changed = false;
                        for &(env_pos, dn) in &let_def_indices {
                            let (sig, op, od) = self.eval_let_def_sig(dn, false)?;
                            if let LocalLvl::LetDef { sig: cur_sig, outer_params, outer_decls } = &mut self.local_env[env_pos].1 {
                                if cur_sig.join_from(&sig) {
                                    changed = true;
                                }
                                for p in op {
                                    if !outer_params.contains(&p) {
                                        outer_params.push(p);
                                        changed = true;
                                    }
                                }
                                for dd in od {
                                    if !outer_decls.contains(&dd) {
                                        outer_decls.push(dd);
                                        changed = true;
                                    }
                                }
                            }
                        }
                        if !changed {
                            break;
                        }
                    }
                }
                if self.emit_errors {
                    for d in defs.iter() {
                        match d {
                            LetDef::Def(dn) => {
                                let _ = self.eval_let_def_sig(dn, true)?;
                            }
                            LetDef::Inst(inst) => {
                                if let (Some(substs), Some(target_mod)) =
                                    (inst.inst_substs.get(), self.loader.inst_targets.get(&(inst as *const InstNode as usize)))
                                {
                                    let imark = self.local_env.len();
                                    for p in &inst.params {
                                        self.local_env.push((p.name, LocalLvl::Bound(0)));
                                    }
                                    let r = self.check_inst_substs(substs, target_mod, inst.loc);
                                    self.local_env.truncate(imark);
                                    r?;
                                }
                            }
                        }
                    }
                }
                let bl = self.check_expr(body, max_allowed)?;
                self.local_env.truncate(mark);
                Ok(bl)
            }
            E::App { name, args, r, .. } => {
                let cname = name_str(*name);
                match r.get() {
                    Res::Decl(d) => {
                        if d.is_var {
                            let el = ExprLvl { level: 1, params: vec![], outer_params: vec![], decls: vec![d.name] };
                            if max_allowed < 1 {
                                self.constrain(&el, max_allowed, n.loc, &cname)?;
                            }
                            return Ok(el);
                        }
                        let lim = max_allowed.min(2);
                        let mut out = ExprLvl { level: 0, params: vec![], outer_params: vec![], decls: vec![d.name] };
                        for a in args {
                            let al = self.check_expr(a, lim)?;
                            self.constrain(&al, 2, n.loc, &cname)?;
                            out.merge(&al);
                        }
                        if max_allowed < 3 {
                            self.constrain(&out, max_allowed, n.loc, &cname)?;
                        }
                        Ok(out)
                    }
                    Res::Def(d) => {
                        let sig = self.loader.sig_of_def(d, self.converging_mod);
                        self.apply_sig(
                            &sig,
                            &|i| !matches!(expected_def_arg(d, i), ExpectedArg::Exact(0)),
                            args,
                            max_allowed,
                            n.loc,
                            &cname,
                            &[],
                            &[],
                        )
                    }
                    Res::Local => {
                        let entry = self.local_env.iter().rev().find(|(nm, _)| *nm == *name).map(|(_, v)| v.clone());
                        match entry {
                            Some(LocalLvl::Param { idx, arity }) => {
                                if arity == 0 {
                                    if idx < self.max_param.len() {
                                        self.max_param[idx] = self.max_param[idx].min(max_allowed);
                                    }
                                    Ok(ExprLvl { level: 0, params: vec![idx], outer_params: vec![], decls: vec![] })
                                } else {
                                    let mut specs = Vec::with_capacity(args.len());
                                    let mut out = ExprLvl::const0();
                                    for a in args {
                                        let al = self.check_expr(a, 3)?;
                                        specs.push((al.level, al.params.clone()));
                                        out.merge(&al);
                                    }
                                    let hc = HoCall { param_idx: idx, arg_specs: specs, max_result: max_allowed };
                                    if !self.ho_calls.contains(&hc) {
                                        self.ho_calls.push(hc);
                                    }
                                    if idx < self.max_param.len() {
                                        self.max_param[idx] = self.max_param[idx].min(max_allowed);
                                    }
                                    Ok(out)
                                }
                            }
                            Some(LocalLvl::OuterParam { outer_idx, arity }) => {
                                if arity == 0 {
                                    self.outer_constraints.push((outer_idx, max_allowed));
                                    Ok(ExprLvl { level: 0, params: vec![], outer_params: vec![outer_idx], decls: vec![] })
                                } else {
                                    let mut out = ExprLvl { level: 0, params: vec![], outer_params: vec![outer_idx], decls: vec![] };
                                    for a in args {
                                        let al = self.check_expr(a, 3)?;
                                        out.merge(&al);
                                    }
                                    self.outer_constraints.push((outer_idx, max_allowed));
                                    Ok(out)
                                }
                            }
                            Some(LocalLvl::Bound(lvl)) => Ok(ExprLvl::fixed(lvl)),
                            Some(LocalLvl::LetDef { sig, outer_params, outer_decls }) => self.apply_sig(
                                &sig,
                                &|i| args.get(i).is_some_and(|a| matches!(a.e, E::Lambda { .. }) || a.op_arg.get()),
                                args,
                                max_allowed,
                                n.loc,
                                &cname,
                                &outer_params,
                                &outer_decls,
                            ),
                            Some(LocalLvl::InstDef(d)) => {
                                let sig = self.loader.sig_of_def(d, self.converging_mod);
                                self.apply_sig(
                                    &sig,
                                    &|i| !matches!(expected_def_arg(d, i), ExpectedArg::Exact(0)),
                                    args,
                                    max_allowed,
                                    n.loc,
                                    &cname,
                                    &[],
                                    &[],
                                )
                            }
                            None => {
                                let mut out = ExprLvl::const0();
                                for a in args {
                                    let al = self.check_expr(a, max_allowed)?;
                                    out.merge(&al);
                                }
                                Ok(out)
                            }
                        }
                    }
                    Res::None => Ok(ExprLvl::const0()),
                }
            }
        }
    }

    fn eval_let_def_sig(&mut self, dn: &'static DefNode, emit: bool) -> R<(OpLevelSig, Vec<usize>, Vec<Name>)> {
        if dn.params.is_empty() {
            let prev_emit = self.emit_errors;
            self.emit_errors = emit;
            let res = self.check_expr(&dn.body, 3);
            self.emit_errors = prev_emit;
            let el = res?;
            return Ok((
                OpLevelSig { base_level: el.level, max_param: vec![], weight: vec![], ho_calls: vec![] },
                el.params,
                el.decls,
            ));
        }
        let mut inner_env: Vec<(Name, LocalLvl)> = Vec::with_capacity(self.local_env.len() + dn.params.len());
        for (nm, lv) in &self.local_env {
            match lv {
                LocalLvl::Param { idx, arity } => {
                    inner_env.push((*nm, LocalLvl::OuterParam { outer_idx: *idx, arity: *arity }));
                }
                other => inner_env.push((*nm, other.clone())),
            }
        }
        for (idx, p) in dn.params.iter().enumerate() {
            inner_env.push((p.name, LocalLvl::Param { idx, arity: p.arity }));
        }
        let mut sub = LevelChecker {
            loader: self.loader,
            me: self.me,
            emit_errors: emit,
            max_param: vec![3; dn.params.len()],
            outer_constraints: vec![],
            ho_calls: vec![],
            local_env: inner_env,
            except_at: self.except_at.clone(),
            decl_max: None,
            converging_mod: self.converging_mod,
        };
        let el = sub.check_expr(&dn.body, 3)?;
        for (opi, lim) in sub.outer_constraints {
            if opi < self.max_param.len() {
                self.max_param[opi] = self.max_param[opi].min(lim);
            }
        }
        let sig = OpLevelSig {
            base_level: el.level,
            max_param: sub.max_param,
            weight: (0..dn.params.len()).map(|i| el.params.contains(&i)).collect(),
            ho_calls: sub.ho_calls,
        };
        Ok((sig, el.outer_params, el.decls))
    }
}

// ---- labels and subexpression selectors (TLA+ version 2; SANY's Generator.selectorToNode) ----

fn sel_text(parts: &[Sel]) -> String {
    let part = |p: &Sel| match p.k {
        SelK::Name(x) => x.to_string(),
        SelK::Num(k) => k.to_string(),
        SelK::Left => "<<".into(),
        SelK::Right => ">>".into(),
        SelK::At => "@".into(),
        SelK::Colon => ":".into(),
        SelK::Args => "(...)".into(),
    };
    parts.iter().map(part).collect::<Vec<_>>().join("!")
}

/// The label `x` of the expression at `at` (a node and how many of its `wraps` are behind us): labels inside another
/// label or inside a LET definition belong to that one. The LETs passed on the way are added to `lets`.
fn find_label(at: (N, usize), x: Name, lets: &mut Vec<&'static [LetDef]>) -> Option<(N, usize)> {
    let (n, depth) = at;
    for (i, w) in n.wraps.iter().enumerate().skip(depth) {
        if let Wrap::Label(l, _) = w {
            return if *l == x { Some((n, i + 1)) } else { None };
        }
    }
    if let E::Let { defs, body, .. } = &n.e {
        lets.push(defs);
        let r = find_label((body, 0), x, lets);
        if r.is_none() {
            lets.pop();
        }
        return r;
    }
    let mut r = None;
    for_children(n, &mut |c| {
        if r.is_none() {
            r = find_label((c, 0), x, lets);
        }
    });
    r
}

/// The definition that `d!parts` denotes: its parameters are those of `d`, then the identifiers bound on the way to
/// the subexpression (label parameters, `!(args)`, `!@`), then those of a LET definition named last; its body is the
/// subexpression inside the LETs it is in. With `exact`, every part must come with the arguments it binds.
fn sub_def(full: Name, d: &'static Def, parts: &'static [Sel], exact: bool) -> Result<&'static Def, String> {
    if let Some(inst) = &d.inst {
        let o = sub_def(full, inst.orig, parts, exact)?;
        let mut def = Def::new(full, [&d.params[..inst.nparams], &o.params[..]].concat(), None, d.module, true, d.loc);
        def.inst = Some(Inst { orig: o, substs: inst.substs.clone(), nparams: inst.nparams, env_cache: RefCell::new(None) });
        return Ok(leak(def));
    }
    let Some(body) = d.body.get() else { return Err(format!("Cannot take subexpression of `{}'.", d.name)) };
    #[derive(PartialEq)]
    enum Prev {
        Def,
        Label,
        Sub,
    }
    let text = |p: &Sel| sel_text(std::slice::from_ref(p));
    // SANY's ArgNum: which of `arity` operands the selector names
    let arg = |p: &Sel, arity: usize| match p.k {
        SelK::Num(k) if k >= 1 && k as usize <= arity => Ok(k as usize - 1),
        SelK::Left if arity > 0 => Ok(0),
        SelK::Right if arity == 2 => Ok(1),
        _ => Err(format!("Nonexistent operand specified by `{}'.", text(p))),
    };
    let binds = |p: &Sel, names: &[Name], params: &mut Vec<Param>| {
        if exact && p.nargs != names.len() {
            return Err(format!("`{}' used with {} argument(s) where {} identifier(s) are bound.", text(p), p.nargs, names.len()));
        }
        params.extend(names.iter().map(|x| Param { name: *x, arity: 0 }));
        Ok(())
    };
    let unsupported = |what: &str| Err(format!("Subexpression selectors are not supported for {}.", what));
    let mut params = d.params.clone();
    let mut lets: Vec<&'static [LetDef]> = vec![];
    let mut cur: (N, usize) = (body, 0);
    let mut prev = Prev::Def;
    let mut i = 0;
    while i < parts.len() {
        let p = &parts[i];
        let (n, mut depth) = cur;
        i += 1;
        match p.k {
            SelK::Name(x) if prev != Prev::Sub => {
                cur = find_label(cur, x, &mut lets).ok_or_else(|| format!("Cannot find label `{}'.", x))?;
                if let Wrap::Label(_, ps) = &cur.0.wraps[cur.1 - 1] {
                    binds(p, ps, &mut params)?;
                }
                prev = Prev::Label;
                continue;
            }
            SelK::Name(x) => {
                let defs = match &n.e {
                    E::Let { defs, .. } if !n.wraps[depth..].iter().any(|w| matches!(w, Wrap::Bullet)) => *defs,
                    _ => return Err("A name selector here must be from a LET clause.".into()),
                };
                let ld = defs.iter().find_map(|ld| match ld {
                    LetDef::Def(ld) if ld.name == x => Some(ld),
                    _ => None,
                });
                let Some(ld) = ld else { return Err(format!("Unknown operator: `{}'.", x)) };
                if exact && p.nargs != ld.params.len() {
                    return Err(format!("The operator {} requires {} arguments.", x, ld.params.len()));
                }
                lets.push(defs);
                params.extend(ld.params.iter().cloned());
                cur = (&ld.body, 0);
                prev = Prev::Def;
                continue;
            }
            SelK::Colon => {
                let named_next = matches!(parts.get(i), Some(Sel { k: SelK::Name(_), .. }));
                if prev == Prev::Sub || !(named_next || (i == parts.len() && prev == Prev::Def)) {
                    return Err("`!:' can be used only after a name and either at the end after an operator name or before an operator name.".into());
                }
                prev = Prev::Sub;
                continue;
            }
            _ => {}
        }
        prev = Prev::Sub;
        while let Some(Wrap::Label(..)) = n.wraps.get(depth) {
            depth += 1;
        }
        if depth < n.wraps.len() {
            // a junction list with one item
            arg(p, 1)?;
            cur = (n, depth + 1);
            continue;
        }
        let binder = matches!(p.k, SelK::Args | SelK::At);
        // quantifier-like constructs: `!(args)` and `!@` go to the body, a number to the set of a bound
        let bounds = |bs: &'static [Bound], body: N, params: &mut Vec<Param>| -> Result<N, String> {
            if binder {
                let names: Vec<Name> = bs.iter().flat_map(|b| b.names.iter().chain(b.tuple.iter()).flatten().copied()).collect();
                binds(p, &names, params)?;
                return Ok(body);
            }
            let sets: Vec<N> = bs.iter().filter_map(|b| b.set.as_deref()).collect();
            Ok(sets[arg(p, sets.len())?])
        };
        let next: N = match &n.e {
            E::Let { defs, body, .. } => {
                if arg(p, 1).is_err() {
                    return Err("A LET/IN expression has only one operand.".into());
                }
                lets.push(defs);
                body
            }
            E::Op(K::And | K::Or, a) if a.len() > 2 && !n.junction => match arg(p, 2)? {
                // a /\ b /\ c is (a /\ b) /\ c, kept here as one node
                0 => return unsupported("the left operand of a chain of infix /\\ or \\/"),
                _ => &a[a.len() - 1],
            },
            E::App { args: a, .. } | E::Op(_, a) => &a[arg(p, a.len())?],
            E::FnApp { f, args } => match arg(p, 2)? {
                0 => f,
                _ if args.len() == 1 => &args[0],
                _ => return unsupported("the argument of a function applied to several arguments"),
            },
            E::Dot { e, field } => match arg(p, 2)? {
                0 => e,
                _ => leak(Node::new(n.loc, E::Str(str_of(*field), Cell::new(Some(*field))))),
            },
            E::Rec(fs, _) | E::RecSet(fs) => &fs[arg(p, fs.len())?].1,
            E::Except { base, updates } => match arg(p, 1 + updates.len())? {
                0 => base,
                _ => return Err("Selecting subexpression of an EXCEPT not yet implemented.".into()),
            },
            E::Case { arms, other } => {
                let Some(p2) = parts.get(i) else { return Err("Subexpression of CASE must have form !i!j.".into()) };
                i += 1;
                let k = arg(p, arms.len() + other.is_some() as usize)?;
                let which = arg(p2, 2).map_err(|_| "Second selector for CASE subexpression must specify one of two operands.".to_string())?;
                match (arms.get(k), which, other) {
                    (Some(a), 0, _) => &a.0,
                    (Some(a), _, _) => &a.1,
                    (None, 1, Some(o)) => o,
                    _ => return Err("Selecting OTHER in a CASE statement.".into()),
                }
            }
            E::FnDef { is_rec, .. } if binder && is_rec.get() => return unsupported("the body of a recursive function definition"),
            E::Quant { bounds: bs, body, .. } | E::SetMap { e: body, bounds: bs } | E::FnDef { bounds: bs, body, .. } => bounds(bs, body, &mut params)?,
            E::Choose { bound, body } | E::SetFilter { bound, pred: body } => bounds(std::slice::from_ref(bound), body, &mut params)?,
            E::TQuant { names, body } if binder => {
                binds(p, names, &mut params)?;
                body
            }
            E::Lambda { params: ps, body } if binder => {
                binds(p, &ps.iter().map(|x| x.name).collect::<Vec<_>>(), &mut params)?;
                body
            }
            E::TQuant { .. } | E::Lambda { .. } => return Err(arg(p, 0).unwrap_err()),
            _ => return Err("Selecting subexpression of expression that has none.".into()),
        };
        cur = (next, 0);
    }
    let mut e = cur.0;
    if matches!(e.e, E::AssumeProve | E::StepRef) {
        return Err("ASSUME/PROVE used where an expression is required.".into());
    }
    let module = e.module.get().or(Some(d.module));
    for defs in lets.into_iter().rev() {
        e = leak(Node::new(e.loc, E::Let { defs, recs: &[], body: e }));
        e.module.set(module);
    }
    Ok(leak(Def::new(full, params, Some(e), d.module, true, d.loc)))
}

// ---- expression levels: 0 constant, 1 state, 2 action, 3 temporal ----
pub fn level_of(n: N) -> i8 {
    let c = n.lvl.get();
    if c >= 0 {
        return c;
    }
    let mut stack = Vec::new();
    let mut discovered = Vec::new();
    let mut seen = HashSet::new();
    let mut saw_cycle = false;
    let l = level_of_inner(n, &mut stack, &mut discovered, &mut seen, None, &mut saw_cycle, true);
    n.lvl.set(l);
    l
}

fn level_of_inner(
    n: N,
    stack: &mut Vec<usize>,
    discovered: &mut Vec<&'static Def>,
    seen_disc: &mut HashSet<usize>,
    env: Option<&HashMap<usize, i8>>,
    saw_cycle: &mut bool,
    cache_nodes: bool,
) -> i8 {
    if cache_nodes {
        let c = n.lvl.get();
        if c >= 0 {
            return c;
        }
    }
    let mut l: i8 = 0;
    macro_rules! up {
        ($x:expr) => {{
            let v = level_of_inner($x, stack, discovered, seen_disc, env, saw_cycle, cache_nodes);
            if v > l {
                l = v;
            }
        }};
    }
    match &n.e {
        E::Num(_) | E::Str(..) | E::Bool(_) | E::At | E::StepRef | E::AssumeProve => {}
        E::App { args, r, .. } => {
            match r.get() {
                Res::Decl(d) => {
                    if d.is_var {
                        l = 1;
                    } else if let Some(s) = d.subst.get() {
                        l = def_level_inner(s, stack, discovered, seen_disc, env, saw_cycle);
                    }
                }
                Res::Def(d) => l = def_level_inner(d, stack, discovered, seen_disc, env, saw_cycle),
                _ => {}
            }
            for (i, a) in args.iter().enumerate() {
                // an action argument that the operator only uses under ENABLED contributes state level
                let av = level_of_inner(a, stack, discovered, seen_disc, env, saw_cycle, cache_nodes);
                let only_enabled = av == 2 && l < 2 && matches!(r.get(), Res::Def(d) if param_only_enabled(d, i));
                if only_enabled {
                    if l < 1 {
                        l = 1;
                    }
                } else if av > l {
                    l = av;
                }
            }
        }
        E::Op(k, a) => match k {
            K::Prime | K::Unchanged | K::BoxAct | K::AngleAct | K::Cdot => l = 2,
            K::Enabled => l = 1,
            K::Always | K::Eventually | K::LeadsTo | K::Guarantee | K::Wf | K::Sf => l = 3,
            _ => {
                for x in a {
                    up!(x);
                }
            }
        },
        E::TQuant { .. } => l = 3,
        E::Quant { bounds, body, .. } | E::FnDef { bounds, body, .. } => {
            for b in bounds {
                if let Some(s) = &b.set {
                    up!(s);
                }
            }
            up!(body);
        }
        E::SetMap { e, bounds } => {
            for b in bounds {
                if let Some(s) = &b.set {
                    up!(s);
                }
            }
            up!(e);
        }
        E::Choose { bound, body } => {
            if let Some(s) = &bound.set {
                up!(s);
            }
            up!(body);
        }
        E::SetFilter { bound, pred } => {
            if let Some(s) = &bound.set {
                up!(s);
            }
            up!(pred);
        }
        E::Lambda { body, .. } => up!(body),
        E::Let { defs, body, .. } => {
            for d in defs.iter() {
                if let LetDef::Def(d) = d {
                    up!(&d.body);
                }
            }
            up!(body);
        }
        E::Case { arms, other } => {
            for (c, e) in arms {
                up!(c);
                up!(e);
            }
            if let Some(o) = other {
                up!(o);
            }
        }
        E::Rec(f, _) | E::RecSet(f) => {
            for (_, e) in f {
                up!(e);
            }
        }
        E::Except { base, updates } => {
            up!(base);
            for (path, val) in updates {
                for p in path {
                    up!(p);
                }
                up!(val);
            }
        }
        E::FnApp { f, args } => {
            up!(f);
            for a in args {
                up!(a);
            }
        }
        E::Dot { e, .. } => up!(e),
    }
    if cache_nodes && !*saw_cycle && stack.is_empty() {
        n.lvl.set(l);
    }
    l
}

fn def_level_body(
    d: &'static Def,
    stack: &mut Vec<usize>,
    discovered: &mut Vec<&'static Def>,
    seen_disc: &mut HashSet<usize>,
    env: Option<&HashMap<usize, i8>>,
    saw_cycle: &mut bool,
) -> i8 {
    let mut l = 0;
    if let Some(inst) = &d.inst {
        l = def_level_inner(inst.orig, stack, discovered, seen_disc, env, saw_cycle);
        let refs = decl_refs(inst.orig);
        let refs = refs.borrow().clone();
        for s in inst.substs.iter() {
            if refs.contains(&s.name) {
                l = l.max(level_of_inner(s.e, stack, discovered, seen_disc, env, saw_cycle, false));
            }
        }
    } else if let Some(b) = d.body.get() {
        l = level_of_inner(b, stack, discovered, seen_disc, env, saw_cycle, false);
    }
    l
}

fn def_level_inner(
    d: &'static Def,
    stack: &mut Vec<usize>,
    discovered: &mut Vec<&'static Def>,
    seen_disc: &mut HashSet<usize>,
    env: Option<&HashMap<usize, i8>>,
    saw_cycle: &mut bool,
) -> i8 {
    let d = d.resolved_chain();
    if d.level.get() >= 0 {
        return d.level.get();
    }
    let id = d as *const Def as usize;
    if let Some(m) = env {
        if let Some(&v) = m.get(&id) {
            return v;
        }
    }
    if stack.contains(&id) {
        *saw_cycle = true;
        return 0;
    }
    let top = stack.is_empty() && env.is_none();
    if seen_disc.insert(id) {
        discovered.push(d);
    }
    stack.push(id);
    let mut local_cycle = false;
    let l = def_level_body(d, stack, discovered, seen_disc, env, &mut local_cycle);
    stack.pop();
    if local_cycle {
        *saw_cycle = true;
    }
    if !local_cycle {
        d.level.set(l);
        return l;
    }
    if top {
        // Compute exact monotone least fixed point across all unresolved cyclic definitions.
        let pending: Vec<&'static Def> = discovered.iter().copied().filter(|x| x.level.get() < 0).collect();
        let mut cur: HashMap<usize, i8> = pending.iter().map(|&x| (x as *const Def as usize, 0)).collect();
        loop {
            let mut changed = false;
            for &x in &pending {
                let xid = x as *const Def as usize;
                let mut d_stack = Vec::new();
                let mut d_disc = Vec::new();
                let mut d_seen = HashSet::new();
                let mut d_cyc = false;
                let nl = def_level_body(x, &mut d_stack, &mut d_disc, &mut d_seen, Some(&cur), &mut d_cyc);
                if nl > cur[&xid] {
                    cur.insert(xid, nl);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for &x in &pending {
            let xid = x as *const Def as usize;
            x.level.set(cur[&xid]);
        }
        return cur[&id];
    }
    l
}

pub fn def_level(d: &'static Def) -> i8 {
    let d = d.resolved_chain();
    if d.level.get() >= 0 {
        return d.level.get();
    }
    let mut stack = Vec::new();
    let mut discovered = Vec::new();
    let mut seen = HashSet::new();
    let mut saw_cycle = false;
    def_level_inner(d, &mut stack, &mut discovered, &mut seen, None, &mut saw_cycle)
}

/// Names of CONSTANT/VARIABLE declarations a definition (transitively) depends on.
pub fn decl_refs(d: &'static Def) -> Rc<RefCell<HashSet<Name>>> {
    if let Some(r) = d.refs.borrow().as_ref() {
        return r.clone();
    }
    let out = Rc::new(RefCell::new(HashSet::new()));
    *d.refs.borrow_mut() = Some(out.clone());
    if let Some(inst) = &d.inst {
        let inner = decl_refs(inst.orig).borrow().clone();
        for s in inst.substs.iter() {
            if inner.contains(&s.name) {
                collect_refs(s.e, &out);
            }
        }
    } else if let Some(b) = d.body.get() {
        collect_refs(b, &out);
    }
    out
}

fn collect_refs(n: N, out: &Rc<RefCell<HashSet<Name>>>) {
    if let E::App { r, .. } = &n.e {
        match r.get() {
            Res::Def(d) => {
                let inner = decl_refs(d);
                if !Rc::ptr_eq(&inner, out) {
                    let items: Vec<Name> = inner.borrow().iter().copied().collect();
                    out.borrow_mut().extend(items);
                }
            }
            Res::Decl(d) => {
                out.borrow_mut().insert(d.name);
            }
            _ => {}
        }
    }
    for_children(n, &mut |c| collect_refs(c, out));
}

/// Calls `f` on every direct child expression of `n` (including LET definitions and instance substitutions).
pub fn for_children(n: N, f: &mut dyn FnMut(N)) {
    let bounds = |bs: &'static [Bound], f: &mut dyn FnMut(N)| {
        for b in bs {
            if let Some(s) = &b.set {
                f(s);
            }
        }
    };
    match &n.e {
        E::Num(_) | E::Str(..) | E::Bool(_) | E::At | E::StepRef | E::AssumeProve => {}
        E::App { args, .. } => {
            for a in args {
                f(a);
            }
        }
        E::Op(_, a) => {
            for x in a {
                f(x);
            }
        }
        E::Case { arms, other } => {
            for (c, e) in arms {
                f(c);
                f(e);
            }
            if let Some(o) = other {
                f(o);
            }
        }
        E::Let { defs, body, .. } => {
            for d in defs.iter() {
                match d {
                    LetDef::Def(d) => f(&d.body),
                    LetDef::Inst(d) => match d.inst_substs.get() {
                        Some(ss) => {
                            for s in ss.iter() {
                                f(s.e);
                            }
                        }
                        None => {
                            for s in &d.substs {
                                f(&s.1);
                            }
                        }
                    },
                }
            }
            f(body);
        }
        E::Quant { bounds: bs, body, .. } | E::FnDef { bounds: bs, body, .. } => {
            bounds(bs, f);
            f(body);
        }
        E::SetMap { e, bounds: bs } => {
            f(e);
            bounds(bs, f);
        }
        E::Choose { bound, body } => {
            if let Some(s) = &bound.set {
                f(s);
            }
            f(body);
        }
        E::SetFilter { bound, pred } => {
            if let Some(s) = &bound.set {
                f(s);
            }
            f(pred);
        }
        E::Rec(fs, _) | E::RecSet(fs) => {
            for (_, e) in fs {
                f(e);
            }
        }
        E::Except { base, updates } => {
            f(base);
            for (path, val) in updates {
                for p in path {
                    f(p);
                }
                f(val);
            }
        }
        E::FnApp { f: fun, args } => {
            f(fun);
            for a in args {
                f(a);
            }
        }
        E::Dot { e, .. } => f(e),
        E::Lambda { body, .. } | E::TQuant { body, .. } => f(body),
    }
}

/// Is the parameterless LET definition `d` a closed constant: no state, no free local identifier (parameter,
/// bound variable, outer LET definition) and only operators without side effects? Its value is then the same
/// wherever the LET is evaluated, and the evaluator computes it once.
pub fn let_closed(d: &'static DefNode) -> bool {
    let c = d.closed.get();
    if c >= 0 {
        return c == 1;
    }
    fn names(b: &'static Bound, bound: &mut Vec<Name>) {
        if let Some(ns) = &b.names {
            bound.extend(ns.iter().copied());
        }
        if let Some(ns) = &b.tuple {
            bound.extend(ns.iter().copied());
        }
    }
    // true: `n` is fine
    fn ok(n: N, bound: &mut Vec<Name>) -> bool {
        let mark = bound.len();
        let r = match &n.e {
            E::At | E::StepRef | E::AssumeProve | E::TQuant { .. } => false,
            E::App { name, args, r, .. } => {
                (match r.get() {
                    Res::Local => bound.contains(name),
                    Res::Decl(dc) => !dc.is_var && dc.subst.get().is_none() && dc.arity == 0,
                    Res::Def(x) => {
                        let x = x.resolved();
                        if x.inst.is_some() {
                            false
                        } else if x.builtin.get().is_some() {
                            // standard modules whose operators are pure functions of their arguments
                            matches!(&*x.module.to_string(), "Naturals" | "Integers" | "Reals" | "Sequences" | "FiniteSets" | "Bags")
                        } else {
                            // a user constant: evaluated once anyway
                            x.params.is_empty() && def_level(x) == 0
                        }
                    }
                    Res::None => false,
                }) && args.iter().all(|a| ok(a, bound))
            }
            E::Quant { bounds, body, .. } | E::FnDef { bounds, body, .. } => {
                let sets = bounds.iter().all(|b| b.set.as_ref().map_or(false, |s| ok(s, bound)));
                if let E::FnDef { recname: Some(rn), .. } = &n.e {
                    bound.push(*rn);
                }
                for b in bounds {
                    names(b, bound);
                }
                sets && ok(body, bound)
            }
            E::SetMap { e, bounds } => {
                let sets = bounds.iter().all(|b| b.set.as_ref().map_or(false, |s| ok(s, bound)));
                for b in bounds {
                    names(b, bound);
                }
                sets && ok(e, bound)
            }
            E::Choose { bound: b, body } | E::SetFilter { bound: b, pred: body } => {
                let set = b.set.as_ref().map_or(false, |s| ok(s, bound));
                names(b, bound);
                set && ok(body, bound)
            }
            E::Lambda { params, body } => {
                bound.extend(params.iter().map(|p| p.name));
                ok(body, bound)
            }
            E::Let { defs, body, .. } => {
                let mut all = true;
                for d in defs.iter() {
                    match d {
                        LetDef::Inst(_) => all = false,
                        LetDef::Def(d) => {
                            bound.push(d.name); // recursive LET operators refer to themselves
                            let m2 = bound.len();
                            bound.extend(d.params.iter().map(|p| p.name));
                            all = all && ok(&d.body, bound);
                            bound.truncate(m2);
                        }
                    }
                }
                all && ok(body, bound)
            }
            _ => {
                let mut all = true;
                for_children(n, &mut |c| all = all && ok(c, bound));
                all
            }
        };
        bound.truncate(mark);
        r
    }
    let r = d.params.is_empty() && level_of(&d.body) == 0 && ok(&d.body, &mut Vec::new());
    d.closed.set(r as i8);
    r
}

/// Can evaluating `n` yield a function constructor directly (through IF/CASE/LET/definitions)? TLC keeps such a
/// function unevaluated when it is immediately applied (f[x]) or is the body of a recursive function.
pub fn tail_fn(n: N) -> bool {
    let c = n.tf.get();
    if c >= 0 {
        return c == 1;
    }
    n.tf.set(0); // recursion guard
    let r = match &n.e {
        E::FnDef { .. } => true,
        E::Op(K::If, a) => tail_fn(&a[1]) || tail_fn(&a[2]),
        E::Case { arms, other } => arms.iter().any(|(_, e)| tail_fn(e)) || other.as_ref().map_or(false, |o| tail_fn(o)),
        E::Let { body, .. } => tail_fn(body),
        E::FnApp { f, .. } => tail_fn(f),
        E::App { args, r, .. } => match r.get() {
            Res::Local => match n.ld.get() {
                Some(LocalDef::Fn) if args.is_empty() => true,
                Some(LocalDef::Let(d)) if args.is_empty() => tail_fn(&d.body),
                _ => false,
            },
            Res::Def(x) => {
                let mut d = x.resolved();
                while let Some(inst) = &d.inst {
                    d = inst.orig.resolved();
                }
                match d.body.get() {
                    Some(b) if d.builtin.get().is_none() => tail_fn(b),
                    _ => false,
                }
            }
            _ => false,
        },
        _ => false,
    };
    n.tf.set(r as i8);
    r
}

/// Does definition `d0` use its i-th parameter only inside ENABLED?
fn param_only_enabled(d0: &'static Def, i: usize) -> bool {
    let mut d = d0.resolved();
    let mut skip = 0;
    while let Some(inst) = &d.inst {
        skip += inst.nparams;
        d = inst.orig.resolved();
    }
    if i < skip {
        return false;
    }
    let i = i - skip;
    let body = match d.body.get() {
        Some(b) if i < d.params.len() => b,
        _ => return false,
    };
    if let Some(Some(v)) = d.enabled_only.borrow().get(i) {
        return *v;
    }
    let pname = d.params[i].name;
    let mut used = false;
    fn walk(x: N, pname: Name, used: &mut bool) -> bool {
        if x.is_k(K::Enabled) {
            *used = true;
            return true;
        }
        if let E::App { name, r, .. } = &x.e {
            if *name == pname && matches!(r.get(), Res::Local) {
                return false;
            }
        }
        let mut ok = true;
        for_children(x, &mut |c| {
            if ok && !walk(c, pname, used) {
                ok = false;
            }
        });
        ok
    }
    let v = walk(body, pname, &mut used) && used;
    let mut c = d.enabled_only.borrow_mut();
    if c.len() <= i {
        c.resize(i + 1, None);
    }
    c[i] = Some(v);
    v
}
