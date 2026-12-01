# fasttlc

**A drop-in TLA+ model checker in Rust with bit-packed finite-domain compilation and a lock-free parallel explorer (zero Java required).**

`fasttlc 0.6.0` is rebased onto `everystate v0.4.6` (retaining full hash-consed state storage, lean safety breadth-first search, SQLite `-store`, periodic `-lncheck`, and `Onfly` safety-shaped temporal checks) while adding finite-domain bit-packed compilation, lock-free parallel state exploration, and general-engine invariant slicing with **100% exact Java `TLC` parity**.

![fasttlc 0.6.0 benchmark speedup vs everystate 0.4.6, fasttlc 0.5.0, and Java TLC](assets/benchmark.svg)

## Install

### Homebrew (macOS Apple Silicon)

```bash
brew install danialhasan/tap/fasttlc
```

### Direct Binary (macOS Apple Silicon)

```bash
curl -fsSL https://github.com/danialhasan/fasttlc/releases/latest/download/fasttlc-aarch64-apple-darwin.tar.gz | tar -xz -C ~/.local/bin
```

### Build from Source (Rust 1.85+)

```bash
cargo install --git https://github.com/danialhasan/fasttlc
```

## Verified Benchmark Results (Apple M2 Pro, Quiescent Interleaved Median of 5, 100% Exact Java `TLC` Parity)

- **74.87x total wall speedup (`w=1`) / 17.74x (`auto`)** over `everystate v0.4.6` (`19.10x` / `8.43x` geometric mean), and **144.33x (`w=1`) / 77.93x (`auto`)** over Java `TLC` (`102.17x` / `71.02x` geometric mean).
- **1.33x faster than `fasttlc 0.5.0` at `-workers auto`** (`73.05 ms` vs `96.92 ms` total across all 5 performance models, winning `10/10` single-thread and multi-thread cells), led by lock-free `AtomicU64Set` + atomic `DirectBitSet` parallel breadth-first search (`Commit` `32.73 -> 19.70 ms`, `1.66x`) and compact L1-resident `fast_guards` pre-filtering (`Philosophers` `24.43 -> 17.32 ms`, `1.41x`).
- **2.85x (`w=1`) / 2.07x (`auto`) faster than `everystate v0.4.6` even with bit-packing disabled (`EVERYSTATE_BITPACK=0`)**, via ValueId `changed_mask` / `invariants_need_mask` slicing, zero-allocation invariant skipping in hash-consed `idmode`, and compiled liveness atoms.
- **13.6x less peak Resident Set Size (RAM) than `everystate v0.4.6`** at `-workers auto` (`17.2 MB` vs `234.4 MB`) and **87.9x less than Java `TLC`** (`1,511.6 MB`).
- **100% exact Java `TLC` parity & soundness verification:** `94/94` upstream tests (`lncheck`, `liveness`, `stepcache`, `regress`, `print`), `22/22` CommunityModules tests, `32/32` adversarial soundness checks (`16` specs × `2` worker modes), `14/14` differential fuzzer cases (`73.2x` faster than Java `TLC`), `10/10` Rust unit tests, and a blind cross-family adversarial soundness audit (`0` P0/P1 findings).

| Model | States (Gen / Dist / Depth) | Java `TLC` (`w=1` / `auto`) | `everystate 0.4.6` (`w=1` / `auto`) | `fasttlc 0.5.0` (`w=1` / `auto`) | **`fasttlc 0.6.0` general (`BP=0`)** | **`fasttlc 0.6.0` bit-packed** (`w=1` / `auto`) | Speedup vs `0.4.6` (`w=1` / `auto`) |
|---|---|---:|---:|---:|---:|---:|---:|
| **Pipeline36** *(36 vars, 12 invs, 3 liveness)* | 18,605 / 4,209 / 28 | 1,127.2 / 807.0 ms | 53.0 / 58.0 ms | 14.7 / 15.2 ms | 35.2 / 38.4 ms | **13.1 / 13.6 ms** | **4.05x / 4.28x** |
| **Commit** *(2PC, 2.3M transitions)* | 2,304,538 / 282,251 / 23 | 5,256.8 / 1,662.0 ms | 1,452.5 / 263.1 ms | 53.5 / 32.7 ms | 1,356.3 / 263.6 ms | **48.5 / 19.7 ms** | **29.97x / 13.35x** |
| **GameOfLife** *(N=4, recursive `Sum` + `sc`)* | 131,072 / 65,536 / 1 | 8,587.8 / 1,914.3 ms | 6,873.1 / 873.9 ms | 12.5 / 10.9 ms | 1,413.7 / 234.4 ms | **11.3 / 10.0 ms** | **608.45x / 87.18x** |
| **Philosophers** *(5-seat deadlock-free)* | 524,551 / 128,889 / 51 | 1,336.6 / 805.3 ms | 266.0 / 76.8 ms | 36.9 / 24.4 ms | 201.3 / 66.2 ms | **30.7 / 17.3 ms** | **8.67x / 4.43x** |
| **Queue** *(bounded FIFO)* | 87,361 / 44,044 / 15 | 453.3 / 504.1 ms | 50.0 / 24.0 ms | 13.0 / 13.7 ms | 48.5 / 23.6 ms | **12.6 / 12.5 ms** | **3.97x / 1.92x** |
| **Store** *(negative bug-detection gate)* | 13 / 12 / 5 (`NoLostUpdates`) | 302.5 / 294.8 ms | 5.5 / 6.2 ms | - | - | **5.2 / 6.6 ms** | **1.05x / 0.94x** |
| **Total (5 perf models)** | | 16,761.7 / 5,692.8 ms | 8,694.6 / 1,295.8 ms | 130.6 / 96.9 ms | 3,055.0 / 626.2 ms | **116.1 / 73.1 ms** | **74.87x / 17.74x** |
| **Geomean Speedup (vs `0.4.6`)** | | 0.19x / 0.12x | 1.00x / 1.00x | 17.2x / 6.7x | 1.61x / 1.46x | **19.10x / 8.43x** | **102.2x / 71.0x vs `TLC`** |
| **Peak RSS (RAM)** | | 680.9 / 1,511.6 MB | 40.2 / 234.4 MB | - | 37.5 / 224.1 MB | **12.6 / 17.2 MB** | **3.2x / 13.6x lower** |

The full autoresearch harness, differential fuzzer, blind adversarial soundness audit trail, and GPU breadth-first search probe (`10.90B states/s` on Tesla T4) live in the companion research repository: [`danialhasan/formal-verification`](https://github.com/danialhasan/formal-verification).

## Quick Start

Drop-in replacement for Java `TLC` command-line flags:

```bash
# Check a TLA+ specification (uses Spec.cfg by default)
fasttlc Spec.tla

# Specify config, workers, or machine-readable JSON output
fasttlc -config Spec.cfg -workers auto Spec.tla
fasttlc -json Spec.tla

# Replay real execution traces (JSON Lines) against your TLA+ spec
fasttlc conform -trace run.jsonl Spec.tla

# Translate a PlusCal algorithm
fasttlc pcal Algorithm.tla

# Java CLI compatibility shim (drop-in for `java -cp tla2tools.jar tlc2.TLC ...`)
fasttlc java -cp tla2tools.jar tlc2.TLC Spec.tla
```

## Attribution & License

`fasttlc` builds the bit-packed finite-domain compiler, lock-free parallel explorer, and invariant-slicing optimizations (`src/bitpack.rs` and engine integrations by Danial Hasan) on top of Matt Carey's MIT-licensed [`everystate`](https://github.com/mattzcarey/everystate) (`v0.4.6`) TLA+ parser, evaluator, PlusCal translator, and conformance checker.

Licensed under the MIT License. See [LICENSE](LICENSE).
