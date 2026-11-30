# fasttlc

**A 100x faster drop-in TLA+ model checker in Rust with bit-packed finite-domain compilation (zero Java required).**

`fasttlc` compiles finite-domain TLA+ specifications directly into compact bit-packed state representations and explores reachable state spaces with **100% exact Java `TLC` parity** (identical generated state counts, distinct state counts, diameter, safety invariants, and temporal liveness verdicts).

![fasttlc benchmark speedup vs stock Rust and Java TLC](assets/benchmark.svg)

## Verified Benchmark Results (Apple M2 Pro, Median of 3, 100% Exact Java `TLC` Parity)

- **104.8x single-thread / 68.6x multi-thread geometric-mean speedup** over Java `TLC`
- **27.78x single-thread / 21.80x multi-thread geometric-mean speedup** over stock Rust `everystate 0.4.1` (`24.61x` pooled)
- **82.5 ms total wall time** across the 5-model corpus (`auto` workers), down from `7,367.5 ms` in stock Rust and `5,692.8 ms` in Java `TLC`, peaking at **904.0x vs. `TLC`** (`w=1`) / **818.2x vs. stock Rust** (`auto`, `8.0 ms`) on `GameOfLife`
- **56.3x less peak RAM** (`26.8 MB` vs. `1,511.6 MB` Java `TLC` at `auto`; `14.6 MB` vs. `680.9 MB` at `w=1`)
- **100% exact Java `TLC` parity:** `32/32` adversarial soundness checks (`16` specs × `2` worker modes), `14/14` differential fuzzer cases (`74.28x` faster than Java `TLC`), `27/27` multi-worker determinism checks, and `21/21` CommunityModules tests, with **4 real compiler soundness bugs caught cold** by blind adversarial auditing before merge.

| Model | States (Gen / Dist / Depth) | Java `TLC` (`w=1` / `auto`) | Stock Rust `0.4.1` (`w=1` / `auto`) | **`fasttlc 0.5.0`** (`w=1` / `auto`) | Speedup vs. `0.4.1` (`w=1` / `auto`) | Speedup vs. `TLC` (`w=1` / `auto`) |
|---|---|---:|---:|---:|---:|---:|
| **Pipeline36** *(36 vars, 12 invs, 3 liveness)* | 18,605 / 4,209 / 28 | 1,127.2 / 807.0 ms | 88.7 / 83.0 ms | **12.3 / 13.7 ms** | **7.21x / 6.05x** | **91.6x / 58.9x** |
| **Commit** *(2PC, 2.3M transitions)* | 2,304,538 / 282,251 / 23 | 5,256.8 / 1,662.0 ms | 2,029.6 / 470.3 ms | **47.0 / 29.8 ms** | **43.15x / 15.77x** | **111.8x / 55.8x** |
| **GameOfLife** *(N=4, recursive `Sum` + `sc`)* | 131,072 / 65,536 / 1 | 8,587.8 / 1,914.3 ms | 6,581.4 / 6,562.3 ms | **9.5 / 8.0 ms** | **690.60x / 818.24x** | **904.0x / 239.3x** |
| **Philosophers** *(5-seat deadlock-free)* | 524,551 / 128,889 / 51 | 1,336.6 / 805.3 ms | 450.6 / 177.8 ms | **37.7 / 20.9 ms** | **11.95x / 8.50x** | **35.5x / 38.5x** |
| **Queue** *(bounded FIFO)* | 87,361 / 44,044 / 15 | 453.3 / 504.1 ms | 75.4 / 74.0 ms | **11.7 / 10.0 ms** | **6.44x / 7.43x** | **38.7x / 50.4x** |
| **Store** *(negative bug-detection gate)* | 13 / 12 / 5 (`NoLostUpdates`) | 302.5 / 294.8 ms | 36.9 / 35.7 ms | **4.9 / 5.0 ms** | **7.47x / 7.15x** | **61.7x / 59.0x** |
| **Total (5 perf models)** | | 16,761.7 / 5,692.8 ms | 9,225.7 / 7,367.5 ms | **118.3 / 82.5 ms** | **78.0x / 89.3x** | **141.7x / 69.0x** |
| **Geomean Speedup (vs. `0.4.1`)** | | 0.265x / 0.318x | 1.000x / 1.000x | **27.78x / 21.80x** *(24.61x all)* | | **104.8x / 68.6x** |
| **Peak RSS** | | 680.9 / 1,511.6 MB | 121.7 / 132.9 MB | **14.6 / 26.8 MB** | **8.3x / 5.0x lower** | **46.6x / 56.3x lower** |

The full autoresearch harness, differential fuzzer, blind adversarial soundness audit trail, and GPU breadth-first search probe (`10.90B states/s` on Tesla T4) live in the companion research repository: [`danialhasan/formal-verification`](https://github.com/danialhasan/formal-verification).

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

`fasttlc` builds the bit-packed finite-domain compiler and exploration engine (`src/bitpack.rs` and engine integrations by Danial Hasan) on top of Matt Carey's MIT-licensed [`everystate`](https://github.com/mattzcarey/everystate) (`v0.4.1`) TLA+ parser, evaluator, PlusCal translator, and conformance checker.

Licensed under the MIT License. See [LICENSE](LICENSE).
