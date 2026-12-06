# Conformance

Real Java `TLC` (`tla2tools.jar`, the Temporal Logic of Actions (`TLA+`) model checker) is the ground-truth reference oracle. Every figure below comes from live differential execution (no cached TLC results) on a Linux x86_64 runner (`AMD EPYC 7B12`, `8` virtual CPUs (vCPUs), `51 GB` Random Access Memory (RAM)) against pinned official `tla2tools.jar` (`TLC 2.20` nightly build, banner `Version 2026.12.06.053005`, SHA-256 `28db9aefb82351b746c3d87cfab58a9c82ae704ebcc9ee7544b79e68462d6f1b`) under `OpenJDK 21.0.13.1`.

Raw machine-readable receipts are committed in [`benchmarks/receipts/`](benchmarks/receipts/) (captured on the `0.6.1` patched codebase immediately prior to bumping `Cargo.toml` from `0.6.0` to `0.6.1`):
- [`benchmarks/receipts/stage1_conformance.json`](benchmarks/receipts/stage1_conformance.json)
- [`benchmarks/receipts/stage2_ci_and_redteam.json`](benchmarks/receipts/stage2_ci_and_redteam.json)
- [`benchmarks/receipts/stage3_benchmark.json`](benchmarks/receipts/stage3_benchmark.json)

Recompute every statistic from raw arrays and audit every count in this document against raw JSON receipts:

```bash
python3 benchmarks/verify_numbers.py --self-test
```

## Exact Comparison Contract

- **`w=1` and `BP=0` (`EVERYSTATE_BITPACK=0`):** `compare_pair()` verifies verdict class (`ok`, exact `invariant:<name>`, `deadlock`, `liveness`, `error`, `parse-error`), exact generated and distinct state counts, exact Breadth-First Search (BFS) depth on passing (`ok`) runs, and exact counterexample trace length on non-liveness violations.
- **`-workers auto`:** Verifies verdict class and exact generated and distinct state counts on passing (`ok`) runs.
- **Not asserted equal by `compare_pair()`:** Raw numeric exit codes on runtime evaluation errors (`TLC 75` vs. `fasttlc 255`), trace conformance rejection codes (`TLC POSTCONDITION 10` vs. `fasttlc conform 20`), and cycle lengths on liveness counterexamples (where multiple valid lassos exist on the same state graph). All such cases are disclosed below.

## Summary Scorecard (Live Java `TLC 2.20` vs. `fasttlc 0.6.1`)

| Corpus / Gate | Result | Modes Verified | Notes |
|---|---|---|---|
| `tlaplus/Examples` (`<= 30s` exhaustive, `149` specs) | **148 / 148 deterministic** (`121 / 121` `<= 5s`) | `w=1`, `-workers auto`, `BP=0` (bit-packing off) | `1` non-deterministic spec (`SpanTreeRandom.cfg`, Pseudo-Random Number Generator (PRNG) seed); **149 / 149** `BP=1` vs `BP=0` |
| Official TLC `test-model` (`414` specs, live Java TLC) | **391 / 410** (`4` TLC timeouts skipped) | `w=1`, `-workers auto`, `BP=0` | **0 unexpected mismatches**; all `19` non-pass cases (`4` randomized + `15` deterministic boundaries) documented below; **411 / 411** `BP=1` vs `BP=0` (`3` infinite-space skips) |
| Continuous Integration (CI) Layer 1: Exhaustive Concurrency (`7` models, incl. `LeaseFence` `1.02M` gen / `201,674` dist) | **7 / 7 (100%)** | `w=1`, `-workers auto`, `BP=0` | Exact `ok` (`exit 0`), exact generated/distinct states, and exact BFS depth (`w=1`, `BP=0`) |
| CI Layer 2: Broken Negative Fault-Injection Gates (`9` `.cfg` files) | **9 / 9 (100%)** | `w=1`, `-workers auto`, `BP=0` | **0% False Acceptance Rate (FAR) / 0% False Rejection Rate (FRR)**; exact verdict, exit code (`11`/`12`/`13`), `w=1` state counts, and minimal BFS trace length on all `8/8` safety/deadlock faults (`LeaseFence_LivenessStarvation` lasso: `3` vs `5`) |
| CI Layer 3: Synthetic `JSONL` Trace Replay (`8` fixtures) | **8 / 8 (100%)** | `fasttlc conform` vs `LeaseFenceTrace.tla` | Deterministic synthetic JSON Lines (`JSONL`) fixtures (`3` valid incl. 6-column partial database-row observations + `5` tampered) replayed live; exact accept/reject and exact first illegal line (`8, 6, 3, 2, 1`; exits `10` vs `20`) |
| Adversarial Soundness & Cross-Family Red-Team (`40` specs) | **40 / 40 verdict-class parity** | `w=1`, `-workers auto`, `BP=0` | `16` core specs (upstream `refs/adversarial`) + `24` red-team (`12` `gpt-6.2-astra`, `12` `claude-fable-5-2`): **21 / 24** exact exit + counts (**20 / 24** exact exit + counts + printed trace length; `23 / 24` match printed trace length alone, with `RedAstraIntermittentFairness` lasso `2` vs `5`); `3` runtime-error specs exit `75` vs `255` (`RedFableCaseNoOther`, `RedAstraLazyBranches` `2` vs `1` gen, `RedAstraWordEdge` errors at `Init` `0/0`) |
| `--strict-sany` Module-Level Forward-Reference Parity | **PASS (`exit 150`)** | Live `TLC 2.20` vs `fasttlc --strict-sany` | Matches Java Syntax Analyzer (SANY) `exit 150` on module-level forward references, top-level `RECURSIVE` arity, and named `THEOREM` forward refs |
| Built-In + Statechart + CommunityModules | **161 / 161 passing** | Native + `fasttlc java` shim | `12` Rust unit tests, `94` Node tests, `33` byte-identical `pstack/statechart` charts, `22` CommunityModules passing fixtures (`0` unexpected fails; upstream `blockedPass: 2, blockedFail: 1`) |

## P0 Bug Caught and Fixed Live During Conformance Audit

During the live 414-spec TLC `test-model` sweep, `symmetry/NQ/MC.cfg` exposed a real false-acceptance bug in `fasttlc 0.6.0`:
- **Observed before fix (`v0.6.0`):** Live Java `TLC 2.20` and upstream `everystate 0.4.6` both reported a temporal liveness violation (`exit 13`, `1,049` generated / `363` distinct observed live during the Stage 1 run, lasso back to state 3), whereas `fasttlc 0.6.0` reported `No error has been found` (`exit 0`).
- **Root cause:** In `src/compile.rs`, `compile_live_angle` compiled `<<A>>_v` with `reading_nxt = true` inside `K::Prime`, but `Found::Arg` (by-name operator parameters such as `Assign(var, idx, val) == var' = ...`), `Found::Let` (zero-argument `LET` bindings), and `fallback()` reused unprimed closures or skipped swapping `ev.cur` with `ev.nxt`. That caused `<<BeginEnq(e)>>_vars` to read the pre-state instead of the post-state, falsely ruling out a fair counterexample cycle.
- **Fix and verification (`0.6.1`):** Fixed primed `Found::Arg`, primed `Found::Let`, and state-swapping `fb_primed` in `src/compile.rs`, locked minimal reproducers (`LivePrimedArg`, `LivePrimedLet`, `LivePrimedFb`) into Rust unit tests, audited via blind cross-family code review (`gpt-6.2-astra` and `claude-fable-5-2`), and re-verified `symmetry/NQ/MC.cfg` live (`exit 13`, `1,049` generated / `363` distinct across `w=1`, `-workers auto`, and `EVERYSTATE_BITPACK=0`).

## `tlaplus/Examples` Corpus (`<= 30s`, Live Java `TLC 2.20`)

Pinned at commit `334c3983a2f44ac78fce89d1d20aa79ceb3e6987`, run with `-Dtlc2.tool.impl.Tool.cdot=true` and `-lncheck final` (plus `-DTLA-Library=tlapm/library:CommunityModules/modules` for Java `TLC` so `TLAPS` and `CommunityModules` resolve identically to `fasttlc`'s bundled modules):

- **All models `<= 30s` (`149` total):** **148 / 148 deterministic models match (`100%`)** across `w=1`, `-workers auto`, and `EVERYSTATE_BITPACK=0` on verdict class, exact generated and distinct state counts, BFS depth (`ok`, `w=1`), and non-liveness counterexample trace length.
- **Models `<= 5s` (`122` total):** **121 / 121 deterministic models match (`100%`)**.
- **Sole non-matching spec (`1`):** `specifications/SpanningTree/SpanTreeRandom.cfg` (uses `RandomElement`, whose state counts depend on the PRNG seed).
- **Bit-packed vs. general engine (`EVERYSTATE_BITPACK=1` vs `0`):** **149 / 149 (`100%`) exact match**.

## Official TLC `test-model` Corpus (`414` Specs, Live Java `TLC 2.20`)

Pinned at `tlaplus/tlaplus` commit `d8fb231de4e4b5d02c1b2ed1ac759c086f694021` (`tlatools/org.lamport.tlatools/test-model`). Every `.tla`/`.cfg` pair is run live on both Java `TLC 2.20` (`-workers 1 -lncheck final`, `90s` timeout) and `fasttlc` (`w=1`, `-workers auto`, and `EVERYSTATE_BITPACK=0`). Note: `stage1_conformance.json` persists aggregate tallies and all `19` `non_pass_w1` entries; passing per-model timings/counts such as `pcal/Detlefs.cfg` (`2,127,012` generated / `952,912` distinct) and `symmetry/NQ/MC.cfg` (`1,049` / `363`) were observed live during the Stage 1 run.

- **Live Java `TLC 2.20` vs. `fasttlc` (`w=1` and `BP=0`):** **391 of 410 completed models match** (`4` models timed out in Java `TLC` at `90s` and were skipped; **0 of the 410 models that completed in Java `TLC` timed out in `fasttlc`**, while `3` of the `4` TLC-timeout infinite-space models also timed out in `fasttlc`).
- **Bit-packed vs. general engine (`BP=1` vs `BP=0`):** **411 of 411 completed models match** (`3` infinite-space models timed out in both; **0** semantic divergences).
- **Complete audit of all 19 non-matching models (`0` unexpected; `4` randomized + `15` deterministic boundaries):**

| Category | Count | Exact Specs in `test-model` | Exact Observed Difference (`TLC` vs. `fasttlc`) |
|---|---:|---|---|
| Result depends on TLC's PRNG seed | 4 | `RandomElement.cfg`, `RandomElementXandY.cfg`, `RandomSubsetNext.cfg`, `examples/SpanningTree/SpanTreeRandom.cfg` | Different PRNG draw from Java `TLC`: `RandomElement` (`908/820` vs `932/841`), `RandomSubsetNext` (`67321/7732` vs `66951/7695`), `SpanTreeRandom` (`113475/10280` vs `1044320/65396`), and **`RandomElementXandY.cfg` flips safety verdict from `invariant:Inv` (`exit 12`, `3/3`) in TLC to `ok` (`exit 0`, `2/1`) in `fasttlc`**. Note: `Github648.cfg` also uses randomization and varies run-to-run (passed in the committed `07:18Z` run giving `391/410`; differed `TLC 650/25` vs `fasttlc 90/9` in an earlier `06:04Z` run with the same jar, so `390/410` is expected PRNG variance). |
| Java `TLC` low-byte Unicode fingerprint collisions | 3 | `UnicodeFunctionFingerprint.cfg`, `UnicodeRecordFingerprint.cfg`, `UnicodeStringFingerprint.cfg` | Java `TLC` hashes strings by low byte only and collapses distinct states (`3/1`); `fasttlc` hashes full UTF-8 and preserves all reachable states (`4/2`). |
| Java `.class` module override | 1 | `UserModuleOverride.cfg` | Loads a custom compiled Java class override requiring a Java Virtual Machine (JVM) (TLC `ok` `exit 0` vs `fasttlc` `liveness` `exit 13`). |
| SANY-only static semantic checks | 4 | `suite/test212.cfg`, `suite/test213.cfg`, `suite/test214.cfg`, `suite/test217.cfg` | Static SANY-only semantic/level errors (TLC `parse-error` `exit 150` vs default `fasttlc` `ok` `exit 0`). |
| TLC internal value/assumption suites | 3 | `EmptySetEqAssume.cfg`, `KSubsetAssume.cfg`, `ValueSemanticsAssume.cfg` | Probe Java `TLC` internal value equality and assumption edge cases (TLC `ok` `exit 0` vs `fasttlc` `exit 10`). |
| TLC lazy set normalization internals | 3 | `NormalizationAssume.cfg`, `NormalizationLiveness.cfg`, `NormalizationTLCSet.cfg` | Depend on Java `TLC`'s lazy set normalization order (TLC `ok` `exit 0` vs `fasttlc` `exit 10` on `NormalizationAssume` and `exit 255` on `NormalizationLiveness` & `NormalizationTLCSet`). |
| Liveness predicate evaluation timing | 1 | `InitialLivenessEvaluationError.cfg` | Java `TLC` evaluates temporal predicates eagerly as each state is found (`exit 151`); `fasttlc` reports safety invariant violation `invariant:Inv` (`exit 12`). |

## Known CLI & Runtime Differences From Base TLC

- **Module-level SANY ordering (`--strict-sany`):** Default mode uses `everystate`'s two-pass resolver (accepting `Spec` written above `Init`/`Next`). Pass `--strict-sany` on `fasttlc <spec>` (or set `FASTTLC_STRICT_SANY=1`, which also gates `fasttlc conform`) to enforce module-level top-level definition-before-use ordering, top-level `RECURSIVE` declaration/arity checking, and named `THEOREM` forward-reference rejection with exact Java SANY `exit 150`. Note: `LET`-internal forward references, `LET RECURSIVE`, unnamed `THEOREM`s, the `fasttlc conform --strict-sany` CLI flag, and full SANY level-checking are not currently gated by `--strict-sany`.
- **Runtime-error & conformance exit codes:** Runtime evaluation errors exit `75` in Java `TLC` vs. `255` in `fasttlc` (observed on `RedAstraWordEdge`, `RedAstraLazyBranches`, and `RedFableCaseNoOther`). Tampered trace validation exits `10` in Java `TLC` (`POSTCONDITION` violation) vs. `20` in `fasttlc conform`.
- **Liveness lasso counterexample lengths & periodic checks:** On temporal liveness violations, both engines return valid lasso counterexamples on the same state graph, which can differ in cycle length when multiple fair cycles exist (e.g., `3` vs `5` on `LeaseFence_LivenessStarvation`, `2` vs `5` on `RedAstraIntermittentFairness`). Under `-lncheck default`, Java `TLC` checks the partial state graph at `3s` then every `60s` by wall clock, whereas `fasttlc` checks at `65,536` expanded states and every 4x growth; pass `-lncheck final` for identical deterministic checking on the complete graph.
- **Diagnostics formatting:** A liveness violation prints `"Temporal properties were violated."` (TLC 2.19 format); newer Java `TLC 2.20` names the violated property. TLC's non-fatal warnings and `"Trace exploration spec path"` lines are omitted.
- **Randomization module:** `RandomElement` and `Randomization` use a different deterministic PRNG stream than Java `TLC`, which can change state counts or safety verdicts (as in `RandomElementXandY.cfg`).
