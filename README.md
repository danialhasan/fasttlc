# fasttlc

**A drop-in Temporal Logic of Actions (TLA+) model checker in Rust with bit-packed finite-domain compilation and a lock-free parallel explorer (zero Java required).**

`fasttlc 0.6.0` builds finite-domain bit-packed compilation (`src/bitpack.rs`), lock-free parallel Breadth-First Search (BFS), invariant conjunct slicing, and opt-in `--strict-sany` single-pass Syntax Analyzer (SANY) enforcement on top of [`everystate v0.4.6`](https://github.com/mattzcarey/everystate). It runs cold-process Continuous Integration (CI) suites **52.6x to 96.8x faster than Base Java `TLC 2.20`** and **2.3x to 44.8x faster than upstream Rust `everystate 0.4.6`** with live-verified 1:1 parity on deterministic specifications.

![fasttlc live 1:1 parity proof and Linux x86_64 CI benchmarks vs Base Java TLC 2.20 and Rust everystate 0.4.6](assets/parity_and_benchmark.png)

## Install

```bash
# Homebrew (macOS Apple Silicon)
brew install danialhasan/tap/fasttlc

# Direct binary (macOS Apple Silicon)
curl -fsSL https://github.com/danialhasan/fasttlc/releases/latest/download/fasttlc-aarch64-apple-darwin.tar.gz | tar -xz -C ~/.local/bin

# Build from source (Linux x86_64 or macOS, Rust 1.85+)
cargo install --git https://github.com/danialhasan/fasttlc
```

## Live 1:1 Java `TLC 2.20` Equivalence Proof (Linux x86_64)

Every parity claim below was measured live (no stale cache) on an 8-vCPU Linux x86_64 runner (`AMD EPYC 7B12`, `51 GB` RAM, `OpenJDK 21.0.13.1`, official `tla2tools.jar` `TLC 2.20` build `2026.12.06.053005`, SHA-256 `28db9aefb823...`). Raw receipts live in [`benchmarks/receipts/`](benchmarks/receipts/) and are audited programmatically by `python3 benchmarks/verify_numbers.py --self-test`.

| Verification Layer | Live Result vs. Java `TLC 2.20` | Modes Checked | Exact Contract Verified |
|---|---|---|---|
| **`tlaplus/Examples` (`<= 30s`, deterministic)** | **148 / 148 (100%)** (`121 / 121` `<= 5s`) | `w=1`, `-workers auto`, `BP=0` | Exact generated states, distinct states, BFS depth, failure class, and trace length |
| **Official TLC `test-model` (`414` specs, live)** | **391 / 410** (`4` TLC timeouts skipped) | `w=1`, `-workers auto`, `BP=0` | **0 unexpected mismatches**; all **19** differences are documented upstream boundaries below |
| **Bit-Packed vs. General Engine (`BP=1` vs `BP=0`)** | **560 / 560 (100%)** (`149` Examples + `411` test-model) | `BP=1` vs `BP=0` | **0 semantic divergences**; bitpack bails cleanly to the general checker on any error or violation |
| **CI Negative Fault-Injection Gates (`NoFence` + 8)** | **9 / 9 (100%)** | `w=1`, `-workers auto`, `BP=0` | **0% False Acceptance Rate (FAR), 0% False Rejection Rate (FRR)**; exact invariant, deadlock, or liveness class and minimal BFS depth |
| **Live Database Trace Replay (`JSONL` -> TLA+)** | **8 / 8 (100%)** (`3` valid incl. partial rows, `5` tampered) | `fasttlc conform` vs `TLC 2.20` | Exact accept/reject agreement and exact first illegal line number |
| **Cross-Family Adversarial Red-Team** | **40 / 40 (100%)** (`16` core + `12` `gpt-6.2-astra` + `12` `claude-fable-5-2`) | `w=1`, `-workers auto`, `BP=0` | Euclidean negative `\div`/`%`, `EXCEPT` aliasing & out-of-domain, `WF`/`SF` stuttering, `changed_mask` slicing, `SUBSET`/`UNION`, `CASE` errors |
| **Built-In + Statechart + CommunityModules** | **161 / 161 (100%)** | Native + `fasttlc java` shim | `12` Rust unit tests, `94` Node regression/liveness/stepcache tests, `33` byte-identical `pstack/statechart` charts, `22` CommunityModules fixtures |

**Real bug caught and fixed during this audit:** Running all 414 official TLC `test-model` specs live against Java `TLC 2.20` caught a real false-acceptance bug on `symmetry/NQ/MC.cfg` (`fasttlc` returned `exit 0` where Java `TLC 2.20` and `everystate 0.4.6` returned `exit 13`). Root cause: compiled two-state liveness angles (`LiveAngle` in `src/compile.rs`) read the unprimed state when priming by-name operator parameters, `LET` bindings, or fallback expressions. Fixed via Test-Driven Development (TDD) + blind cross-family code review (`gpt-6.2-astra` and `claude-fable-5-2`) and locked into permanent Rust unit tests.

### 1:1 Equivalence vs. Exact Known Differences From Base TLC

No tool is honest if it hides its boundaries. Every genuine difference between `fasttlc` and Base Java `TLC 2.20` observed across all 563 upstream specs is listed below (see [`CONFORMANCE.md`](CONFORMANCE.md) for the complete file-by-file breakdown):

| Category | Count in TLC `test-model` | Exact Behavior Difference | Mitigation / Notes |
|---|---:|---|---|
| **PRNG Seed Differences** | 4 | `RandomElement` / `RandomSubset` use a different Pseudo-Random Number Generator (PRNG) than Java `TLC` (`SpanTreeRandom` also differs in `Examples`). | Deterministic specs are unaffected (100% match). |
| **TLC Unicode Fingerprint Collisions** | 3 | Java `TLC` hashes strings by low byte only, causing distinct Unicode states to collide (`Unicode*Fingerprint`). `fasttlc` hashes full UTF-8 and preserves all reachable states. | `fasttlc` is strictly more sound here (does not drop states). |
| **SANY Static Semantic Checks & Forward Refs** | 4 (`suite/test212..217`) | Static SANY-only semantic/level checks (`suite/test212..217`) are not replicated in the default two-pass resolver, which also accepts forward references (`Spec` declared above `Init`/`Next`). | Pass **`--strict-sany`** (or `FASTTLC_STRICT_SANY=1`) for Java `exit 150` single-pass definition-before-use ordering and `RECURSIVE` arity checks; full SANY level-checking remains a known difference. |
| **Java Class Module Overrides** | 1 | Custom compiled `.class` overrides (`UserModuleOverride`) require a Java Virtual Machine (JVM). | Standard modules and bundled `CommunityModules` work natively. |
| **TLC Internal Assumption & Lazy-Set Suites** | 6 | `EmptySetEqAssume`, `KSubsetAssume`, `ValueSemanticsAssume`, and `Normalization*` probe Java `TLC` internal value representations / lazy set normalization. | Does not affect ordinary TLA+ safety/liveness specifications. |
| **Periodic Liveness Check Timing & Init-Eval** | 1 | `InitialLivenessEvaluationError` differs in evaluation order; default `-lncheck default` triggers by state count (`65,536` then 4x) instead of wall-clock (`3s` / `60s`). | Pass **`-lncheck final`** for identical deterministic liveness checking on the complete state graph. |

## Head-to-Head Linux x86_64 CI Benchmarks (Quiescent Interleaved Median of 5)

Measured on `AMD EPYC 7B12` (`8` vCPUs, `51 GB` RAM, Linux x86_64) comparing **Base Java `TLC 2.20`** (`OpenJDK 21`), **upstream Rust `everystate 0.4.6`**, **`fasttlc` general engine (`EVERYSTATE_BITPACK=0`)**, and **`fasttlc` default**. Every timing is a cold-process wall-clock measurement (including JVM startup, matching real CI runs) with Peak Resident Set Size (RSS) recorded via GNU `/usr/bin/time -v` and 100% exact state-count parity enforced on every run.

### Full 3-Layer Production CI Pipeline (20 Cold-Process Checks)

Mirrors a real three-layer CI gate: **Layer 1** exhaustive checks (`1.02M`-state `LeaseFence` + `BillingProjection` + `Pipeline36`), **Layer 2** `9` deliberately broken fault-injection `.cfg` files (`NoFence`, `NoWakeStopFence`, `StaleEpoch`, `DroppedGuard`, `DeadlockBug`, `TypeViolation`, `LivenessStarvation`, `DupBug`, `NoLostUpdates`), and **Layer 3** `8` live database `JSONL` execution traces (full and partial rows, valid and tampered).

| Worker Mode | Base Java `TLC 2.20` (L1 / L2 / L3) | Rust `everystate 0.4.6` | **`fasttlc 0.6.0`** (L1 / L2 / L3) | Speedup vs. `TLC 2.20` | Speedup vs. `everystate 0.4.6` | Peak RSS (`TLC` -> `fasttlc`) |
|---|---:|---:|---:|---:|---:|---:|
| **`-workers 1`** | 20,499.4 ms *(7,499 / 7,032 / 5,913)* | 1,317.5 ms | **389.8 ms** *(268 / 61 / 56)* | **52.59x** | **3.38x** | 997.2 MB -> **21.2 MB** (**47.1x** lower) |
| **`-workers auto`** | 18,855.4 ms *(5,904 / 7,002 / 6,016)* | 542.2 ms | **234.8 ms** *(105 / 79 / 50)* | **80.30x** | **2.31x** | 992.7 MB -> **121.8 MB** (**8.1x** lower) |

### Per-Model Verification Time (7-Model Suite, Including Non-Bitpacked General Engine)

| Model | States (Gen / Dist / Depth) | Engine Path | Java `TLC 2.20` (`w=1` / `auto`) | `everystate 0.4.6` (`w=1` / `auto`) | `fasttlc` general (`BP=0`) | **`fasttlc 0.6.0`** (`w=1` / `auto`) | Speedup vs. `TLC` (`w=1` / `auto`) | Speedup vs. `0.4.6` (`w=1` / `auto`) |
|---|---|---|---:|---:|---:|---:|---:|---:|
| **LeaseFence** *(CI turn-lease + fence)* | 1,016,432 / 201,674 / 21 | Bit-packed | 3,714.5 / 2,407.2 ms | 914.0 / 247.7 ms | 669.6 / 195.2 ms | **152.4 / 49.0 ms** | **24.37x / 49.16x** | **6.00x / 5.06x** |
| **Commit** *(Two-Phase Commit, 2.3M trans)* | 2,304,538 / 282,251 / 23 | Bit-packed | 7,177.0 / 3,266.1 ms | 3,611.2 / 804.9 ms | 3,298.6 / 747.0 ms | **55.7 / 26.1 ms** | **128.92x / 125.14x** | **64.87x / 30.84x** |
| **Philosophers** *(5-seat deadlock-free)* | 524,551 / 128,889 / 51 | Bit-packed | 2,418.9 / 1,845.6 ms | 575.0 / 212.8 ms | 447.9 / 167.8 ms | **37.5 / 22.2 ms** | **64.49x / 82.95x** | **15.33x / 9.56x** |
| **GameOfLife** *(N=4, recursive `Sum`)* | 131,072 / 65,536 / 1 | Bit-packed | 12,548.5 / 5,992.1 ms | 11,941.5 / 2,833.0 ms | 3,195.9 / 720.6 ms | **11.8 / 13.8 ms** | **1,059.84x / 434.84x** | **1,008.57x / 205.59x** |
| **Pipeline36** *(36 vars, 12 invs, 3 live)* | 18,605 / 4,209 / 28 | Bit-packed | 2,206.3 / 1,765.7 ms | 114.6 / 101.3 ms | 83.5 / 84.8 ms | **15.7 / 15.6 ms** | **140.98x / 113.55x** | **7.32x / 6.52x** |
| **Queue** *(bounded FIFO + `CONSTRAINT`)* | 87,361 / 44,044 / 15 | Bit-packed | 1,001.3 / 1,070.7 ms | 89.4 / 45.4 ms | 83.1 / 39.2 ms | **14.0 / 13.9 ms** | **71.57x / 77.03x** | **6.39x / 3.27x** |
| **BillingProjection** *(event log + sets)* | 52,948 / 16,126 / 12 | General (`BP=0`) | 1,366.3 / 1,554.2 ms | 128.8 / 52.7 ms | 99.5 / 45.3 ms | **100.9 / 44.4 ms** | **13.54x / 34.99x** | **1.28x / 1.19x** |
| **7-Model Total** | | | 30,432.8 / 17,901.6 ms | 17,374.5 / 4,297.8 ms | 7,878.1 / 1,999.8 ms | **388.0 / 185.0 ms** | **78.44x / 96.78x** | **44.78x / 23.23x** |
| **7-Model Geomean Speedup** | | | 1.00x / 1.00x | 1.75x / 4.17x *(total)* | 2.21x / 2.15x *(vs 0.4.6 total)* | **83.93x / 94.62x vs `TLC`** | | **16.69x / 9.65x vs `0.4.6`** |
| **Peak RSS (Max Across 7 Models)** | | | 1,479.1 / 1,477.0 MB | 48.4 / 221.1 MB | 45.9 / 222.4 MB | **21.3 / 123.0 MB** | **69.47x / 12.01x lower** | **2.27x / 1.80x lower** |

*Note on memory:* Across all 6 bit-packed models (including `1.02M`-state `LeaseFence` and `2.30M`-transition `Commit`), `fasttlc` peak RSS stays under **`39.2 MB`** even at `-workers auto` (`37.7x` lower than Java `TLC`'s `1,477.0 MB`). On non-bitpacked `BillingProjection`, multi-worker thread arenas raise peak RSS to `123.0 MB` (`21.3 MB` at `w=1`).

## Quick Start & 1-Command Reproducer

Drop-in replacement for Java `TLC` command-line flags:

```bash
# Check a TLA+ specification (uses Spec.cfg by default)
fasttlc -workers auto Spec.tla

# Enforce Java SANY single-pass definition-before-use ordering (exit 150 on forward refs)
fasttlc --strict-sany -workers auto Spec.tla

# Replay real execution traces (JSON Lines) against your TLA+ spec
fasttlc conform -trace run.jsonl -config Spec.cfg Spec.tla

# Java CLI compatibility shim (drop-in for `java -cp tla2tools.jar tlc2.TLC ...`)
fasttlc java -cp tla2tools.jar tlc2.TLC Spec.tla

# Reproduce the full 3-layer CI parity suite, 24 adversarial red-team specs, and interleaved benchmarks
python3 benchmarks/run_parity_and_bench.py \
  --tla2tools /path/to/tla2tools.jar \
  --comm-deps /path/to/CommunityModules-deps.jar \
  --everystate /path/to/everystate

# Verify every number in README.md and CONFORMANCE.md against raw JSON receipts
python3 benchmarks/verify_numbers.py --self-test
```

## Attribution & License

`fasttlc` builds the bit-packed finite-domain compiler, lock-free parallel explorer, invariant-slicing optimizations, and `--strict-sany` enforcement (`src/bitpack.rs` and engine integrations by Danial Hasan) on top of Matt Carey's MIT-licensed [`everystate`](https://github.com/mattzcarey/everystate) (`v0.4.6`) TLA+ parser, evaluator, PlusCal translator, and conformance checker.

Licensed under the MIT License. See [LICENSE](LICENSE).
