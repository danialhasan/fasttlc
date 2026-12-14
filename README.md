# fasttlc

**A drop-in Temporal Logic of Actions (TLA+) model checker in Rust with bit-packed finite-domain compilation and a lock-free parallel explorer (zero Java required).**

`fasttlc 0.6.1` builds finite-domain bit-packed compilation (`src/bitpack.rs`), lock-free parallel Breadth-First Search (BFS), invariant conjunct slicing, and opt-in `--strict-sany` module-level Syntax Analyzer (SANY) enforcement on top of [`everystate v0.4.6`](https://github.com/mattzcarey/everystate). On our Linux x86_64 Continuous Integration (CI) benchmark suite, it runs cold-process checks **52.6x to 96.8x faster than Base Java `TLC 2.20`** and **2.3x to 44.8x faster than upstream Rust `everystate 0.4.6`**, with live-verified **148 / 148 (100%)** deterministic parity on `tlaplus/Examples` (`<= 30s`) and **391 / 410** parity on TLC's own `test-model` suite (**0 unexpected mismatches**; all **19** upstream differences documented below).

![fasttlc live 1:1 conformance audit and Linux x86_64 CI benchmarks vs Base Java TLC 2.20 and Rust everystate 0.4.6](assets/parity_and_benchmark.png)

**Benchmark scope.** The [seven-model benchmark](benchmarks/receipts/stage3_benchmark.json) identifies fasttlc 0.6.0 and everystate 0.4.6 on Linux. The version in the introduction is newer. Five cold launches per cell include startup time. Ratios calculated from median times give geometric means of 16.68× with one worker and 9.64× with automatic workers against everystate. Using rounded per-model ratios reproduces the displayed 16.69× and 9.65×. The [one-worker conformance record](benchmarks/receipts/stage1_conformance.json) includes four skips and 19 differences among 414 official test models. The exact-match claims below apply only to the named checks and subsets.

## Install

```bash
# Homebrew (macOS Apple Silicon)
brew install danialhasan/tap/fasttlc

# Direct binary (Linux x86_64)
curl -fsSL https://github.com/danialhasan/fasttlc/releases/latest/download/fasttlc-x86_64-unknown-linux-gnu.tar.gz | tar -xz -C ~/.local/bin

# Direct binary (macOS Apple Silicon)
curl -fsSL https://github.com/danialhasan/fasttlc/releases/latest/download/fasttlc-aarch64-apple-darwin.tar.gz | tar -xz -C ~/.local/bin

# Build from source (Linux x86_64 or macOS, Rust 1.85+)
cargo install --git https://github.com/danialhasan/fasttlc
```

## Live Java `TLC 2.20` Conformance Audit (Linux x86_64)

Every parity claim below was measured live (no stale cache) on an 8-virtual-CPU (vCPU) Linux x86_64 runner (`AMD EPYC 7B12`, `51 GB` Random Access Memory (RAM), `OpenJDK 21.0.13.1`) against pinned official `tla2tools.jar` (`TLC 2.20` nightly build, banner `Version 2026.12.06.053005`, SHA-256 `28db9aefb823...`). Raw receipts live in [`benchmarks/receipts/`](benchmarks/receipts/) (recorded on the `0.6.1` patched codebase immediately prior to bumping the crate version string from `0.6.0` to `0.6.1`) and are verified by `python3 benchmarks/verify_numbers.py --self-test` (recomputing per-run `samples_ms` stats for all model and pipeline totals, and checking layer splits and peak RSS against stored receipt summaries).

**Exact comparison contract:** At `-workers 1` (`w=1`) and with bit-packing disabled (`EVERYSTATE_BITPACK=0`, `BP=0`), differential verification compares verdict class (`ok`, exact violated `invariant:<name>`, `deadlock`, `liveness`, `error`), exact generated and distinct state counts, exact BFS depth on passing (`ok`) runs, and exact counterexample trace length on non-liveness violations. At `-workers auto`, differential verification compares verdict class and exact state counts on passing runs. Differences in runtime-error exit codes (`TLC 75` vs. `fasttlc 255`), trace-rejection exit codes (`TLC 10` vs. `fasttlc conform 20`), and liveness lasso cycle lengths are documented transparently below.

| Verification Layer | Live Result vs. Java `TLC 2.20` | Modes Checked | Exact Contract Verified |
|---|---|---|---|
| **`tlaplus/Examples` (`<= 30s`, deterministic)** | **148 / 148 (100%)** (`121 / 121` `<= 5s`) | `w=1`, `-workers auto`, `BP=0` | Exact verdict class, generated/distinct states, BFS depth (`ok`, `w=1`), and non-liveness trace length |
| **Official TLC `test-model` (`414` specs, live)** | **391 / 410** (`4` TLC timeouts skipped) | `w=1`, `-workers auto`, `BP=0` | **0 unexpected mismatches**; all **19** upstream differences (`4` randomized + `15` deterministic boundary cases) documented below |
| **Bit-Packed vs. General Engine (`BP=1` vs `BP=0`)** | **560 / 560 (100%)** (`149` Examples + `411` test-model) | `BP=1` vs `BP=0` | **0 semantic divergences** (`3` infinite-space models timed out in both); bitpack bails cleanly to the general checker on violations/errors |
| **CI Layer 1: Exhaustive Concurrency (`7` models)** | **7 / 7 (100%)** (incl. `1.02M` generated / `201,674` distinct `LeaseFence`) | `w=1`, `-workers auto`, `BP=0` | Exact `ok` (`exit 0`), exact generated/distinct states, and exact BFS depth (`w=1`, `BP=0`) |
| **CI Layer 2: Broken Fault Gates (`NoFence` + 8)** | **9 / 9 (100%)** | `w=1`, `-workers auto`, `BP=0` | **0% False Acceptance Rate (FAR), 0% False Rejection Rate (FRR)**; exact verdict, exit (`11`/`12`/`13`), `w=1` state counts, and minimal BFS trace length on all `8/8` safety/deadlock faults (`LeaseFence_LivenessStarvation` lasso: `3` vs `5`) |
| **CI Layer 3: Synthetic `JSONL` Trace Replay** | **8 / 8 (100%)** (`3` valid incl. partial DB-column rows, `5` tampered) | `fasttlc conform` vs `TLC 2.20` | Deterministic synthetic JSON Lines (`JSONL`) fixtures replayed live; exact accept/reject and exact first illegal line (`8, 6, 3, 2, 1`; exits `10` vs `20`) |
| **Cross-Family Adversarial Red-Team** | **40 / 40 verdict-class parity** (`16` core in `refs/adversarial` + `12` `gpt-6.2-astra` + `12` `claude-fable-5-2`) | `w=1`, `-workers auto`, `BP=0` | On the `24` red-team specs: **21 / 24** exact exit + state counts (**20 / 24** exact trace length); `3` runtime-error specs exit `75` (TLC) vs `255` (`fasttlc`), with `RedAstraWordEdge` erroring at `Init` (`0/0`) and `RedAstraLazyBranches` at `2` vs `1` gen |
| **Built-In + Statechart + CommunityModules** | **161 / 161 passing** | Native + `fasttlc java` shim | `12` Rust unit tests, `94` Node tests, `33` byte-identical `pstack/statechart` charts, `22` CommunityModules passing fixtures (`0` unexpected fails; upstream `blockedPass: 2, blockedFail: 1`) |

**Real bug caught and fixed during this audit:** Running all 414 official TLC `test-model` specs live against Java `TLC 2.20` caught a real false-acceptance bug on `symmetry/NQ/MC.cfg` (present in `v0.6.0`: `fasttlc` returned `exit 0` where Java `TLC 2.20` and `everystate 0.4.6` returned `exit 13`). Root cause: compiled two-state liveness angles (`LiveAngle` in `src/compile.rs`) read the unprimed state when priming by-name operator parameters, zero-argument `LET` bindings, or fallback expressions. Fixed in `0.6.1` via Test-Driven Development (TDD) + blind cross-family code review (`gpt-6.2-astra` and `claude-fable-5-2`) and locked into permanent Rust unit tests.

### Exact Known Differences From Base Java `TLC 2.20`

Every genuine difference between `fasttlc` and Base Java `TLC 2.20` observed across all 563 upstream specs and our CI/red-team suites is listed below (see [`CONFORMANCE.md`](CONFORMANCE.md) for the complete file-by-file breakdown):

| Category | Count in TLC `test-model` | Exact Behavior Difference | Mitigation / Notes |
|---|---:|---|---|
| **PRNG & `RandomElement` Differences** | 4 | `RandomElement` / `RandomSubset` use a different Pseudo-Random Number Generator (PRNG) than Java `TLC` (`SpanTreeRandom` also differs in `Examples`). On `RandomElementXandY.cfg`, the different draw flips the safety verdict from `invariant:Inv` (`exit 12`, `3/3`) in Java `TLC` to `ok` (`exit 0`, `2/1`) in `fasttlc`. | Avoid randomized operators in deterministic CI gates. |
| **TLC Unicode Fingerprint Collisions** | 3 | Java `TLC` hashes strings by low byte only, collapsing distinct Unicode states (`Unicode*Fingerprint`). `fasttlc` hashes full UTF-8 and preserves all reachable states (`1` vs `2` distinct). | `fasttlc` does not drop distinct Unicode states. |
| **SANY Static Semantic Checks & Forward Refs** | 4 (`suite/test212, 213, 214, 217`) | Static SANY-only semantic/level checks (`suite/test212, 213, 214, 217`: TLC `exit 150`, `fasttlc` `exit 0`) are not replicated in the default two-pass resolver, which also accepts forward references (`Spec` declared above `Init`/`Next`). | Pass **`--strict-sany`** on `fasttlc <spec>` (or `FASTTLC_STRICT_SANY=1`, which also gates `fasttlc conform`) for module-level top-level ordering, top-level `RECURSIVE` arity checks, and named `THEOREM` forward-ref rejection (`exit 150`). `LET`-internal forward refs, `LET RECURSIVE`, unnamed `THEOREM`s, the `conform --strict-sany` CLI flag, and full SANY level-checking remain outside `--strict-sany`. |
| **Java Class Module Overrides** | 1 | Custom compiled `.class` overrides (`UserModuleOverride`: TLC `ok`, `fasttlc` `exit 13`) require a Java Virtual Machine (JVM). | Standard modules and bundled `CommunityModules` work natively. |
| **TLC Internal Assumption & Lazy-Set Suites** | 6 | `EmptySetEqAssume`, `KSubsetAssume`, `ValueSemanticsAssume`, and `NormalizationAssume` exit `10` (`fasttlc`) where Java `TLC` exits `0`; `NormalizationLiveness` and `NormalizationTLCSet` abort with `exit 255` where Java `TLC` exits `0`. | Deterministic upstream `test-model` boundary cases probing Java `TLC` internal value representations and lazy set normalization. |
| **Liveness Timing, Lasso Length & Error Exit Codes** | 1 (`InitialLivenessEvaluationError`) | `InitialLivenessEvaluationError` exits `151` in TLC (eager temporal eval) vs `invariant:Inv` `exit 12` in `fasttlc`. Default `-lncheck default` triggers by state count (`65,536` then 4x) vs wall-clock (`3s`/`60s`). Liveness counterexamples can report valid lassos of different lengths on the same graph (`3` vs `5` on `LeaseFence_LivenessStarvation`). Runtime evaluation errors exit `75` in TLC vs `255` in `fasttlc`; trace rejection exits `10` (TLC `POSTCONDITION`) vs `20` (`fasttlc conform`). | Pass **`-lncheck final`** for deterministic liveness checking on the complete state graph; check non-zero exit / failure class rather than exact `75` vs `255` error codes. |

## Head-to-Head Linux x86_64 CI Benchmarks (Quiescent Interleaved Median of 5)

Measured on `AMD EPYC 7B12` (`8` vCPUs, `51 GB` RAM, Linux x86_64) comparing **Base Java `TLC 2.20`** (`OpenJDK 21`), **upstream Rust `everystate 0.4.6`**, **`fasttlc` general engine (`EVERYSTATE_BITPACK=0`)**, and **`fasttlc` default**. Every timing is a cold-process wall-clock measurement (including JVM startup, matching real CI runs) with Peak Resident Set Size (RSS) recorded via GNU `/usr/bin/time -v` (in MiB, `kbytes / 1024`) and 100% exact state-count parity enforced on every per-model run (and verdict-class parity on every CI pipeline run).

### Full 3-Layer TLC-Facing CI Pipeline (20 Cold-Process Checks)

Modeled on the TLC-facing layers of production CI pipelines: **Layer 1** exhaustive checks (`LeaseFence` `1.02M` generated / `201,674` distinct + `BillingProjection` + `Pipeline36`), **Layer 2** `9` deliberately broken fault-injection `.cfg` files (`NoFence`, `NoWakeStopFence`, `StaleEpoch`, `DroppedGuard`, `DeadlockBug`, `TypeViolation`, `LivenessStarvation`, `DupBug`, `NoLostUpdates`), and **Layer 3** `8` deterministic synthetic `JSONL` trace fixtures (full and 6-column partial database-row projections, valid and tampered) replayed live through `fasttlc conform` vs. Java `TLC`.

| Worker Mode | Base Java `TLC 2.20` (L1 / L2 / L3) | Rust `everystate 0.4.6` | **`fasttlc 0.6.1`** (L1 / L2 / L3) | Speedup vs. `TLC 2.20` | Speedup vs. `everystate 0.4.6` | Peak RSS (`TLC` -> `fasttlc`) |
|---|---:|---:|---:|---:|---:|---:|
| **`-workers 1`** | 20,499.4 ms *(7,499 / 7,032 / 5,913)* | 1,317.5 ms | **389.8 ms** *(268 / 61 / 56)* | **52.59x** | **3.38x** | 997.2 MiB -> **21.2 MiB** (**47.1x** lower) |
| **`-workers auto`** | 18,855.4 ms *(5,904 / 7,002 / 6,016)* | 542.2 ms | **234.8 ms** *(105 / 79 / 50)* | **80.30x** | **2.31x** | 992.7 MiB -> **121.8 MiB** (**8.1x** lower) |

### Per-Model Verification Time (7-Model Suite, Including Non-Bitpacked General Engine)

| Model | States (Gen / Dist / Depth) | Engine Path | Java `TLC 2.20` (`w=1` / `auto`) | `everystate 0.4.6` (`w=1` / `auto`) | `fasttlc` general (`BP=0`) | **`fasttlc 0.6.1`** (`w=1` / `auto`) | Speedup vs. `TLC` (`w=1` / `auto`) | Speedup vs. `0.4.6` (`w=1` / `auto`) |
|---|---|---|---:|---:|---:|---:|---:|---:|
| **LeaseFence** *(CI turn-lease + fence)* | 1,016,432 / 201,674 / 21 | Bit-packed | 3,714.5 / 2,407.2 ms | 914.0 / 247.7 ms | 669.6 / 195.2 ms | **152.4 / 49.0 ms** | **24.37x / 49.16x** | **6.00x / 5.06x** |
| **Commit** *(Two-Phase Commit, 2.3M gen)* | 2,304,538 / 282,251 / 23 | Bit-packed | 7,177.0 / 3,266.1 ms | 3,611.2 / 804.9 ms | 3,298.6 / 747.0 ms | **55.7 / 26.1 ms** | **128.92x / 125.14x** | **64.87x / 30.84x** |
| **Philosophers** *(5-seat deadlock-free)* | 524,551 / 128,889 / 51 | Bit-packed | 2,418.9 / 1,845.6 ms | 575.0 / 212.8 ms | 447.9 / 167.8 ms | **37.5 / 22.2 ms** | **64.49x / 82.95x** | **15.33x / 9.56x** |
| **GameOfLife** *(N=4, recursive `Sum`)* | 131,072 / 65,536 / 1 | Bit-packed | 12,548.5 / 5,992.1 ms | 11,941.5 / 2,833.0 ms | 3,195.9 / 720.6 ms | **11.8 / 13.8 ms** | **1,059.84x / 434.84x** | **1,008.57x / 205.59x** |
| **Pipeline36** *(36 vars, 12 invs, 3 live)* | 18,605 / 4,209 / 28 | Bit-packed | 2,206.3 / 1,765.7 ms | 114.6 / 101.3 ms | 83.5 / 84.8 ms | **15.7 / 15.6 ms** | **140.98x / 113.55x** | **7.32x / 6.52x** |
| **Queue** *(bounded FIFO + `CONSTRAINT`)* | 87,361 / 44,044 / 15 | Bit-packed | 1,001.3 / 1,070.7 ms | 89.4 / 45.4 ms | 83.1 / 39.2 ms | **14.0 / 13.9 ms** | **71.57x / 77.03x** | **6.39x / 3.27x** |
| **BillingProjection** *(event log + sets)* | 52,948 / 16,126 / 12 | General (`BP=0`) | 1,366.3 / 1,554.2 ms | 128.8 / 52.7 ms | 99.5 / 45.3 ms | **100.9 / 44.4 ms** | **13.54x / 34.99x** | **1.28x / 1.19x** |
| **7-Model Total** | | | 30,432.8 / 17,901.6 ms | 17,374.5 / 4,297.8 ms | 7,878.1 / 1,999.8 ms | **388.0 / 185.0 ms** | **78.44x / 96.78x** | **44.78x / 23.23x** |
| **7-Model Geomean Speedup** | | | 1.00x / 1.00x | 1.75x / 4.17x *(total)* | 2.21x / 2.15x *(vs 0.4.6 total)* | **83.93x / 94.62x vs `TLC`** | | **16.69x / 9.65x vs `0.4.6`** |
| **Peak RSS (Max Across 7 Models)** | | | 1,479.1 / 1,477.0 MiB | 48.4 / 221.1 MiB | 45.9 / 222.4 MiB | **21.3 / 123.0 MiB** | **69.47x / 12.01x lower** | **2.27x / 1.80x lower** |

*Notes on memory & rounding:* Across all 6 bit-packed models (including `LeaseFence` `1.02M` generated / `201,674` distinct at `35.6 MiB` auto and `Commit` `2.30M` generated / `282,251` distinct at `39.21 MiB` auto), `fasttlc` peak RSS stays under **`40 MiB` (`<= 39.21 MiB`)** even at `-workers auto` (`37.7x` lower than Java `TLC`'s `1,477.0 MiB`). On non-bitpacked `BillingProjection`, multi-worker thread arenas raise peak RSS to `123.0 MiB` (`21.3 MiB` at `w=1`). On the 7-model geometric mean vs. `everystate 0.4.6`, the committed receipt stores `16.69x / 9.65x` (from 2-decimal rounded per-model speedups); recomputing directly from unrounded medians yields `16.68x / 9.64x`.

## Quick Start & 1-Command Reproducer

Drop-in replacement for Java `TLC` command-line flags:

```bash
# Check a TLA+ specification (uses Spec.cfg by default)
fasttlc -workers auto Spec.tla

# Enforce module-level Java SANY definition-before-use ordering (exit 150 on forward refs)
fasttlc --strict-sany -workers auto Spec.tla

# Replay execution traces (JSON Lines) against your TLA+ spec
fasttlc conform -trace run.jsonl -config Spec.cfg Spec.tla

# Java CLI compatibility shim (drop-in for `java -cp tla2tools.jar tlc2.TLC ...`)
fasttlc java -cp tla2tools.jar tlc2.TLC Spec.tla

# Reproduce the 3-layer CI parity suite, 24 adversarial red-team specs, and interleaved benchmarks
python3 benchmarks/run_parity_and_bench.py \
  --tla2tools /path/to/tla2tools.jar \
  --comm-deps /path/to/CommunityModules-deps.jar \
  --everystate /path/to/everystate

# Verify raw per-run samples_ms recomputations (models & CI totals), layer splits, peak RSS, and doc tokens
python3 benchmarks/verify_numbers.py --self-test
```

## Attribution & License

`fasttlc` builds the bit-packed finite-domain compiler, lock-free parallel explorer, invariant-slicing optimizations, and `--strict-sany` enforcement (`src/bitpack.rs` and engine integrations by Danial Hasan) on top of Matt Carey's MIT-licensed [`everystate`](https://github.com/mattzcarey/everystate) (`v0.4.6`) TLA+ parser, evaluator, PlusCal translator, and conformance checker.

Licensed under the MIT License. See [LICENSE](LICENSE).
