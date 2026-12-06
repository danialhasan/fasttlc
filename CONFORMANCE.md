# Conformance

Real Java `TLC` (`tla2tools.jar`, the Temporal Logic of Actions (`TLA+`) model checker) is the ground-truth reference oracle. Every figure below comes from live differential execution (no cached TLC results) on a Linux x86_64 runner (`AMD EPYC 7B12`, `8` vCPUs, `51 GB` RAM) against pinned official `tla2tools.jar` (`TLC 2.20` build `2026.12.06.053005`, SHA-256 `28db9aefb82351b746c3d87cfab58a9c82ae704ebcc9ee7544b79e68462d6f1b`) under `OpenJDK 21.0.13.1`.

Raw machine-readable receipts are committed in [`benchmarks/receipts/`](benchmarks/receipts/):
- [`benchmarks/receipts/stage1_conformance.json`](benchmarks/receipts/stage1_conformance.json)
- [`benchmarks/receipts/stage2_ci_and_redteam.json`](benchmarks/receipts/stage2_ci_and_redteam.json)
- [`benchmarks/receipts/stage3_benchmark.json`](benchmarks/receipts/stage3_benchmark.json)

Audit every count in this document against raw JSON receipts:

```bash
python3 benchmarks/verify_numbers.py --self-test
```

## Summary Scorecard (Live Java `TLC 2.20` vs. `fasttlc 0.6.0`)

| Corpus / Gate | Result | Modes Verified | Notes |
|---|---|---|---|
| `tlaplus/Examples` (`<= 30s` exhaustive, `149` specs) | **148 / 148 deterministic** (`121 / 121` `<= 5s`) | `w=1`, `-workers auto`, `BP=0` (bit-packing off) | `1` non-deterministic spec (`SpanTreeRandom.cfg`, Pseudo-Random Number Generator (PRNG) seed); **149 / 149** `BP=1` vs `BP=0` |
| Official TLC `test-model` (`414` specs, live Java TLC) | **391 / 410** (`4` TLC timeouts skipped) | `w=1`, `-workers auto`, `BP=0` | **0 unexpected mismatches**; all `19` non-pass cases are documented upstream differences below; **411 / 411** `BP=1` vs `BP=0` |
| Continuous Integration (CI) Layer 1: Exhaustive Concurrency (`7` models, incl. `1.02M` `LeaseFence`) | **7 / 7 (100%)** | `w=1`, `-workers auto`, `BP=0` | Exact generated states, distinct states, and Breadth-First Search (BFS) depth |
| CI Layer 2: Broken Negative Fault-Injection Gates (`9` `.cfg` files) | **9 / 9 (100%)** | `w=1`, `-workers auto`, `BP=0` | **0% False Acceptance Rate (FAR) / 0% False Rejection Rate (FRR)**; exact exit code, violated invariant/deadlock/liveness, and minimal BFS trace length |
| CI Layer 3: Live Database Trace Checking (`8` JSON Lines (`JSONL`) traces) | **8 / 8 (100%)** | `fasttlc conform` vs `LeaseFenceTrace.tla` | `3` valid (incl. partial database-row observations) + `5` tampered; exact accept/reject and exact first illegal line |
| Adversarial Soundness & Cross-Family Red-Team (`40` specs) | **40 / 40 (100%)** | `w=1`, `-workers auto`, `BP=0` | `16` core soundness specs + `12` `gpt-6.2-astra` + `12` `claude-fable-5-2` |
| `--strict-sany` Forward-Reference Parity | **PASS (`exit 150`)** | Live `TLC 2.20` vs `fasttlc --strict-sany` | Matches Java Syntax Analyzer (SANY) `exit 150` on forward references & undeclared recursion |
| Built-In + Statechart + CommunityModules | **161 / 161 (100%)** | Native + `fasttlc java` shim | `12` Rust unit tests, `94` Node tests, `33` byte-identical `pstack/statechart` charts, `22` CommunityModules fixtures |

## P0 Bug Caught and Fixed Live During Conformance Audit

During the live 414-spec TLC `test-model` sweep, `symmetry/NQ/MC.cfg` exposed a real false-acceptance bug in `fasttlc 0.6.0`:
- **Observed before fix:** Live Java `TLC 2.20` and upstream `everystate 0.4.6` both reported a temporal liveness violation (`exit 13`, `1,049` generated, `363` distinct, lasso back to state 3), whereas `fasttlc` reported `No error has been found` (`exit 0`).
- **Root cause:** In `src/compile.rs`, `compile_live_angle` compiled `<<A>>_v` with `reading_nxt = true` inside `K::Prime`, but `Found::Arg` (by-name operator parameters such as `Assign(var, idx, val) == var' = ...`), `Found::Let` (zero-argument `LET` bindings), and `fallback()` reused unprimed closures or skipped swapping `ev.cur` with `ev.nxt`. That caused `<<BeginEnq(e)>>_vars` to read the pre-state instead of the post-state, falsely ruling out a fair counterexample cycle.
- **Fix and verification:** Fixed primed `Found::Arg`, primed `Found::Let`, and state-swapping `fb_primed` in `src/compile.rs`, locked minimal reproducers (`LivePrimedArg`, `LivePrimedLet`, `LivePrimedFb`) into Rust unit tests, audited via blind cross-family code review (`gpt-6.2-astra` and `claude-fable-5-2`), and re-verified `symmetry/NQ/MC.cfg` returns `exit 13` with exact state counts (`1,049` / `363`) across `w=1`, `-workers auto`, and `EVERYSTATE_BITPACK=0`.

## `tlaplus/Examples` Corpus (`<= 30s`, Live Java `TLC 2.20`)

Pinned at commit `334c3983a2f44ac78fce89d1d20aa79ceb3e6987`, run with `-Dtlc2.tool.impl.Tool.cdot=true` and `-lncheck final` (plus `-DTLA-Library=tlapm/library:CommunityModules/modules` for Java `TLC` so `TLAPS` and `CommunityModules` resolve identically to `fasttlc`'s bundled modules):

- **All models `<= 30s` (`149` total):** **148 / 148 deterministic models match 1:1** (`100%`) across `w=1`, `-workers auto`, and `EVERYSTATE_BITPACK=0` on result kind, exact generated state count, exact distinct state count, BFS depth (`w=1`), and counterexample trace length.
- **Models `<= 5s` (`122` total):** **121 / 121 deterministic models match 1:1** (`100%`).
- **Sole non-matching spec (`1`):** `specifications/SpanningTree/SpanTreeRandom.cfg` (uses `RandomElement`, whose state counts depend on the Pseudo-Random Number Generator (PRNG) seed).
- **Bit-packed vs. general engine (`EVERYSTATE_BITPACK=1` vs `0`):** **149 / 149 (100%) exact match**.

## Official TLC `test-model` Corpus (`414` Specs, Live Java `TLC 2.20`)

Pinned at `tlaplus/tlaplus` commit `d8fb231de4e4b5d02c1b2ed1ac759c086f94021` (`tlatools/org.lamport.tlatools/test-model`). Every `.tla`/`.cfg` pair is run live on both Java `TLC 2.20` (`-workers 1 -lncheck final`, `90s` timeout) and `fasttlc` (`w=1`, `-workers auto`, and `EVERYSTATE_BITPACK=0`).

- **Live Java `TLC 2.20` vs. `fasttlc` (`w=1` and `BP=0`):** **391 of 410 completed models match 1:1** (`4` models time out in Java `TLC` itself and are skipped; `0` models time out in `fasttlc`, including `pcal/Detlefs.cfg` which passes with `2,127,012` generated / `952,912` distinct states).
- **Bit-packed vs. general engine (`BP=1` vs `BP=0`):** **411 of 411 completed models match 1:1** (`3` infinite-space models time out in both; **0** semantic divergences).
- **Complete audit of all 19 non-matching models (`0` unexpected):**

| Category | Count | Exact Specs in `test-model` | Explanation |
|---|---:|---|---|
| Result depends on TLC's PRNG seed | 4 | `RandomElement.cfg`, `RandomElementXandY.cfg`, `RandomSubsetNext.cfg`, `examples/SpanningTree/SpanTreeRandom.cfg` | Different PRNG sequence from Java `TLC` (`Github648.cfg` passes live on `TLC 2.20`). |
| Java `TLC` low-byte Unicode fingerprint collisions | 3 | `UnicodeFunctionFingerprint.cfg`, `UnicodeRecordFingerprint.cfg`, `UnicodeStringFingerprint.cfg` | Java `TLC` hashes strings by low byte only and collapses distinct states; `fasttlc` hashes full UTF-8 and preserves all reachable states. |
| Java `.class` module override | 1 | `UserModuleOverride.cfg` | Loads a custom compiled Java class override requiring a Java Virtual Machine (JVM). |
| SANY-only semantic checks | 4 | `suite/test212.cfg`, `suite/test213.cfg`, `suite/test214.cfg`, `suite/test217.cfg` | Static SANY-only checks not replicated in the default two-pass resolver. Use `--strict-sany` for single-pass definition-before-use ordering. |
| TLC internal value/assumption suites | 3 | `EmptySetEqAssume.cfg`, `KSubsetAssume.cfg`, `ValueSemanticsAssume.cfg` | Probe Java `TLC` internal value equality and assumption edge cases. |
| TLC lazy set normalization internals | 3 | `NormalizationAssume.cfg`, `NormalizationLiveness.cfg`, `NormalizationTLCSet.cfg` | Depend on Java `TLC`'s lazy set normalization order. |
| Liveness predicate evaluation timing | 1 | `InitialLivenessEvaluationError.cfg` | Java `TLC` evaluates temporal predicates eagerly as each state is found; `fasttlc` checks safety invariants first (`Inv` violated) before temporal checking. |

## Known CLI & Runtime Differences From Base TLC

- **Single-pass SANY ordering (`--strict-sany`):** Default mode uses `everystate`'s two-pass resolver (accepting `Spec` written above `Init`/`Next`). Pass `--strict-sany` (or `FASTTLC_STRICT_SANY=1`) to enforce Java SANY single-pass definition-before-use ordering, `RECURSIVE` arity checking, and `THEOREM` forward-reference rejection with exact `exit 150`.
- **Periodic liveness checking (`-lncheck default`):** Java `TLC` checks the partial state graph at `3s` then every `60s` by wall clock; `fasttlc` checks at `65,536` expanded states and every 4x growth. Both exit `13` on violation, potentially at different partial state counts. Pass `-lncheck final` for deterministic identical checking on the complete graph.
- **Diagnostics formatting:** A liveness violation prints `"Temporal properties were violated."` (TLC 2.19 format); newer Java `TLC 2.20` names the violated property. TLC's non-fatal warnings and `"Trace exploration spec path"` lines are omitted.
- **Randomization module:** `RandomElement` and `Randomization` use a different deterministic PRNG stream than Java `TLC`.
