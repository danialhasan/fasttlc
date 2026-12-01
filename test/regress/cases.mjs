// Small specifications from bug reports, each with the result Java TLC gives (exit status, states generated,
// distinct states). test/regress.test.ts runs them with every evaluator setting.
//
// A case gives its root module either inline (`tla`) or as a file under test/regress (`file`), and its
// configuration either inline (`cfg`) or as the file next to the module (`<module>.cfg`, when `cfg` is absent).
// `also` lists further module files the root module extends or instantiates.
const m = (name, ext, body) => `---- MODULE ${name} ----\nEXTENDS ${ext}\n${body}\n====\n`;
const INV = 'INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n';
// issue 10: a definition whose value is a lazy filtered set, first read inside Print, kept its first value
const stale = (R, Inv, extra = '') => m('T', 'TLC, FiniteSets, Naturals', `VARIABLE b\n${extra}\nR == ${R}\nId(x) == x\nInit == b = FALSE\nNext == b' = TRUE\nInv == ${Inv}`);
const P = 'Print(0, R = {})';
export const cases = [
  { name: 'issue18-cardinality-of-nested-filter', cfg: INV, tla: m('T', 'FiniteSets, Naturals', `Keys == {"p", "q"} \\X {"x", "y"}\nVARIABLE on\nInit == on = [k \\in Keys |-> FALSE]\nNext == \\E k \\in Keys : on' = [on EXCEPT ![k] = TRUE]\nOpen == {k \\in Keys : on[k]}\nInv == Cardinality({k \\in Open : k[1] = "p"}) <= 1`) },
  ...[['cross', '{k \\in {0} \\X {0} : b}'], ['tuple-pattern', '{<<x, y>> \\in {0} \\X {0} : b}'], ['subset', '{k \\in SUBSET {0} : b}'], ['fcnset', '{f \\in [{0} -> {0}] : b}'],
    ['recset', '{r \\in [a : {0}] : b}'], ['named-base', '{k \\in S : b}', 'S == {0} \\X {0}'], ['explicit', '{k \\in {0} : b}'], ['interval', '{k \\in 0..0 : b}']]
    .map(([n, R, extra]) => ({ name: 'issue10-print-' + n, cfg: INV, tla: stale(R, P, extra) })),
  ...[['printt', 'PrintT(R) /\\ R = {}'], ['cardinality', 'Print(0, Cardinality(R) = 0)'], ['exists', 'Print(0, ~\\E k \\in R : TRUE)'], ['plain', 'R = {}'], ['id', 'Id(R) = {}']]
    .map(([n, Inv]) => ({ name: 'issue10-inv-' + n, cfg: INV, tla: stale('{k \\in {0} \\X {0} : b}', Inv) })),
  // issue 3: a lazy filtered set assigned in Init reads a variable assigned by an earlier conjunct
  { name: 'issue3-init-filter', cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLES a, y\nInit == /\\ a = TRUE\n        /\\ y = {row \\in {1, 2} \\X {3} : a}\nNext == UNCHANGED <<a, y>>`) },
  { name: 'issue3-init-filter-in-definition', cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLES a, y\nF == {row \\in {1, 2} \\X {3} : a}\nInit == /\\ a \\in {TRUE, FALSE}\n        /\\ y = F\nNext == UNCHANGED <<a, y>>`) },
  { name: 'issue3-init-filter-nested', cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLES a, y\nInit == /\\ a \\in {TRUE, FALSE}\n        /\\ y = <<[f |-> {row \\in {1, 2} \\X {3} : a}], {{s \\in SUBSET {1} : a}}>>\nNext == UNCHANGED <<a, y>>`) },
  { name: 'issue3-init-filter-in-choice', cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLES a, y\nInit == /\\ a \\in {TRUE, FALSE}\n        /\\ y \\in {{row \\in {1, 2} \\X {3} : a}, {}}\nNext == UNCHANGED <<a, y>>`) },
  // the same in a step, with the predicate on the old and on the new state
  { name: 'next-filter-of-old-state', cfg: INV, tla: m('T', 'Naturals, FiniteSets', `VARIABLES n, y\nInit == n = 0 /\\ y = {}\nNext == /\\ n < 3 /\\ n' = n + 1\n        /\\ y' = {p \\in (0..3) \\X (0..1) : p[1] <= n}\nInv == Cardinality(y) = 2 * n`) },
  { name: 'next-filter-of-new-state', cfg: INV, tla: m('T', 'Naturals, FiniteSets', `VARIABLES n, y\nInit == n = 0 /\\ y = {}\nNext == \\E d \\in 1..2 : /\\ n < 4 /\\ n' = n + d\n        /\\ y' = {p \\in (1..6) \\X (0..1) : p[1] <= n'}\nInv == Cardinality(y) = 2 * n`) },
  { name: 'filter-in-let-used-twice', cfg: INV, tla: m('T', 'Naturals, FiniteSets', `VARIABLES n, y\nInit == n = 0 /\\ y = {}\nNext == LET S == {p \\in (0..3) \\X (0..1) : p[1] < n'} IN /\\ n < 3 /\\ n' = n + 1 /\\ y' = S \\cup y\nLive == {p \\in (0..3) \\X (0..1) : p[1] < n}\nInv == y = Live /\\ Cardinality(Live) = 2 * n`) },
  { name: 'issue15-exists-over-filtered-function-set', cfg: 'SPECIFICATION Spec\nINVARIANT Sound\n', file: 'Issue15.tla' },
  // behaviours fixed while porting (test/regress/port): parser rules, lazy sets, ALIAS, INSTANCE of an extended module
  { name: 'port-alias', file: 'port/Alias.tla' },
  { name: 'port-axiom-skip', file: 'port/AxiomSkip.tla' },
  { name: 'port-lazy-cup', file: 'port/LazyCup.tla' },
  { name: 'port-lazy-param', file: 'port/LazyParam.tla' },
  { name: 'port-lazy-union', file: 'port/LazyUnion.tla' },
  { name: 'port-instance-of-extended-module', file: 'port/MCBase.tla', also: ['port/Base.tla'] },
  { name: 'port-precedence-conflict-prefix-infix', file: 'port/PrecConflict.tla' },
  { name: 'port-precedence-conflict-infix-prefix', file: 'port/PrecConflict2.tla' },
  { name: 'port-step-reference', file: 'port/StepRef.tla' },
  // issue 31: an argument that reads the next state, passed down a chain of definitions, was recomputed at
  // every use (exponential in the depth). The test fails by timing out.
  { name: 'issue31-primed-argument-chain', file: 'Issue31.tla', cfg: 'SPECIFICATION Spec\nPROPERTY PropPrimed\nCHECK_DEADLOCK FALSE\n' },
  ...['P1', 'P2', 'P3'].map(p => ({ name: 'step-predicate-' + p, file: 'StepPair.tla', cfg: `SPECIFICATION Spec\nPROPERTY ${p}\nCHECK_DEADLOCK FALSE\n` })),
  { name: 'step-predicate-action-constraint', file: 'StepPair.tla', cfg: 'SPECIFICATION Spec\nACTION_CONSTRAINT C1\nCHECK_DEADLOCK FALSE\n' },
  // labels and subexpression selectors (TLA+ version 2), and three uses that SANY rejects
  { name: 'labels-and-subexpression-selectors', file: 'Labels.tla', also: ['LabelsBase.tla'] },
  ...[['label-not-found', 'F == lab:: 1', 'F!other'], ['label-without-bound-identifier', 'F == \\A i \\in {1} : lab:: i = 1', 'F!lab'], ['selector-of-missing-operand', 'F == <<1, 2>>', 'F!3']]
    .map(([n, def, e]) => ({ name: n, cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLE b\n${def}\nInit == b = ${e}\nNext == UNCHANGED b`) })),
  // issue 59: `X <- [M]Def` where the specification reaches the standard module M only through another one
  { name: 'issue59-scoped-override-of-a-module-reached-through-another', cfg: 'CONSTANT Nat <- [Naturals]MyNat\nSPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n',
    tla: m('G', 'Integers', `---- MODULE Base ----\nEXTENDS Integers\nVARIABLES x\nSpec == x = 0 /\\ [][(x \\in Nat /\\ x' = x + 1)]_x\n====\nVARIABLES x\nF == INSTANCE Base\nSpec == F!Spec\nMyNat == 0..1`) },
  // issue 50: a set of records or a product too large to build is an error, not an abort for lack of memory
  // (TLC: exit 10, an assumption that cannot be evaluated), and one with an empty component is empty
  ...[['record-set', '(CHOOSE r \\in [a: 1..1000, b: 1..1000, c: 1..1000] : r.a = 1).a = 1'], ['product', '(CHOOSE t \\in (1..1000) \\X (1..2000000) : t[1] = 1)[1] = 1'], ['empty-component', '\\A r \\in [a: {}, b: 1..1000000000] : r.b >= 1']]
    .map(([n, e]) => ({ name: 'issue50-huge-' + n, cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `ASSUME ${e}\nVARIABLE x\nInit == x = 0\nNext == x' = x`) })),
  // issue 45: a lazy filtered set whose predicate reads the state through a delayed binding (a LET name, an
  // operator argument, the substitution of an instance) was taken for a constant and kept its first value
  ...Object.entries({
    let: ["C == LET x == n IN {p \\in {0} \\X (1..2) : p[2] <= x}", 'Cardinality({p \\in C : TRUE}) = n'],
    'let-direct': ["C == LET x == n IN {p \\in {0} \\X (1..2) : p[2] <= x}", 'Cardinality(C) = n'],
    argument: ["F(x) == {p \\in {0} \\X (1..2) : p[2] <= x}\nC == F(n)", 'Cardinality({p \\in C : TRUE}) = n'],
    'function-argument': ["G(f) == {p \\in (DOMAIN f) \\X (1..2) : p[2] <= f[0]}\nC == G([y \\in {0} |-> n])", 'Cardinality({p \\in C : TRUE}) = n'],
    instance: ["---- MODULE Inner ----\nEXTENDS Naturals\nCONSTANT K\nC == {p \\in {0} \\X (1..2) : p[2] <= K}\n====\nI == INSTANCE Inner WITH K <- n\nC == I!C", 'Cardinality({p \\in C : TRUE}) = n'],
    'primed-argument': ["F(x) == {p \\in {0} \\X (1..2) : p[2] <= x}\nK(S) == Card(S') = Card(S) + 1", "[][K(F(n))]_n"],
  }).map(([n, [defs, inv]]) => ({ name: 'issue45-filter-reads-state-through-' + n, cfg: `INIT Init\nNEXT Next\n${inv.startsWith('[]') ? 'PROPERTY' : 'INVARIANT'} Inv\nCHECK_DEADLOCK FALSE\n`,
    tla: m('T', 'Naturals, FiniteSets', `VARIABLE n\nCard(S) == Cardinality({p \\in S : TRUE})\n${defs}\nInit == n = 0\nNext == n < 2 /\\ n' = n + 1\nInv == ${inv}`) })),
  { name: 'issue45-filter-in-a-guard', cfg: 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n', tla: m('T', 'Naturals, FiniteSets', "VARIABLES n, k\nC == LET x == n IN {p \\in {0} \\X (1..2) : p[2] <= x}\nInit == n = 0 /\\ k = 0\nInc == n < 2 /\\ n' = n + 1 /\\ UNCHANGED k\nUse == Cardinality({p \\in C : TRUE}) > k /\\ k' = k + 1 /\\ UNCHANGED n\nNext == Inc \\/ Use") },
  { name: 'issue45-filter-assigned-to-a-variable', cfg: INV, tla: m('T', 'Naturals, FiniteSets', "VARIABLES n, y\nF(x) == {p \\in {0} \\X (1..2) : p[2] <= x}\nInit == n = 0 /\\ y = F(n)\nNext == n < 2 /\\ n' = n + 1 /\\ y' = F(n')\nInv == Cardinality(y) = n") },
  // issue 58: an initial state is checked as soon as it is found, as in TLC: a violation comes before a
  // later state that cannot be computed, and an invariant sees what Init had done when the state was found
  ...[['violation-before-a-failing-state', 'Integers', 'x \\in {1, 2} /\\ (10 \\div (2 - x)) >= 0', 'x # 1'], ['invariant-reads-what-init-set', 'Integers, TLC', 'x \\in 1..3 /\\ TLCSet(1, x)', 'TLCGet(1) = x'], ['invariant-fails-on-the-first', 'Integers, TLC', 'x \\in 1..3 /\\ TLCSet(1, x)', 'TLCGet(1) = 3']]
    .map(([n, ext, init, inv]) => ({ name: 'issue58-initial-state-' + n, cfg: INV, tla: m('T', ext, `VARIABLE x\nInit == ${init}\nNext == UNCHANGED x\nInv == ${inv}`) })),
  // issue 61: TLCFP gave 0 for every value, so an invariant comparing fingerprints never failed
  { name: 'issue61-tlcfp-distinguishes-values', cfg: INV, tla: m('T', 'Naturals, TLC, TLCExt', "VARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == TLCFP(x) = TLCFP(0) /\\ TLCFP(<<x, 1>>) = TLCFP([i \\in 1..2 |-> IF i = 1 THEN x ELSE 1]) /\\ TLCFP(0..x) = TLCFP({i \\in {0, 1, 2} : i <= x})") },
  // issue 49: the k-subsets of a finite set are a finite set, also when there are too many to enumerate;
  // two SUBSETs are equal when their bases are
  { name: 'issue49-large-ksubset-is-finite', cfg: 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n', tla: m('T', 'Naturals, FiniteSets, FiniteSetsExt', "ASSUME IsFiniteSet(kSubset(10, 1..30)) /\\ Cardinality(kSubset(10, 1..30)) = 30045015\nASSUME SUBSET (1..30) = SUBSET (1..30) /\\ SUBSET (1..30) # SUBSET (1..31)\nVARIABLE x\nInit == x = 0\nNext == x' = x") },
  // issue 60: after a run without a violation, CounterExample is the empty graph and its trace is empty
  { name: 'issue60-counterexample-of-a-clean-run', cfg: 'INIT Init\nNEXT Next\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n', tla: m('T', 'Naturals, TLC, TLCExt', "VARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nPost == CounterExample = [action |-> {}, state |-> {}] /\\ ToTrace(CounterExample) = <<>>") },
];
