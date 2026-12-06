#!/usr/bin/env python3
"""
One-command reproducer for fasttlc 1:1 Java TLC parity verification and
interleaved head-to-head CI benchmarks.

Usage:
  python3 benchmarks/run_parity_and_bench.py \
      --fasttlc target/release/fasttlc \
      --everystate /path/to/everystate \
      --tla2tools /path/to/tla2tools.jar \
      --comm-deps /path/to/CommunityModules-deps.jar \
      --runs 5
"""
import argparse
import os
import subprocess
import sys
from pathlib import Path


def main():
    repo = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(description="Run fasttlc 3-layer CI parity suite, 24 red-team specs, and interleaved benchmarks.")
    ap.add_argument("--fasttlc", default=str(repo / "target/release/fasttlc"))
    ap.add_argument("--everystate", default="everystate")
    ap.add_argument("--tla2tools", required=True, help="Path to pinned tla2tools.jar (Java TLC 2.20)")
    ap.add_argument("--comm-deps", required=True, help="Path to CommunityModules-deps.jar (for Json trace replay)")
    ap.add_argument("--runs", type=int, default=5, help="Interleaved rounds per benchmark cell (default: 5)")
    ap.add_argument("--out-dir", default=str(repo / "benchmarks/receipts"))
    ap.add_argument("--skip-bench", action="store_true", help="Run parity + adversarial verification only")
    args = ap.parse_args()

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    # 1. Regenerate deterministic JSONL Layer-3 traces
    subprocess.run([sys.executable, str(repo / "benchmarks/ci_suite/generate_traces.py")], check=True)

    # 2. Run Stage 2: 3-layer CI parity suite + 24 cross-family adversarial red-team specs
    env = os.environ.copy()
    env.update({
        "FASTTLC_ROOT": str(repo),
        "FASTTLC_BIN": str(Path(args.fasttlc).resolve()),
        "TLA2TOOLS_JAR": str(Path(args.tla2tools).resolve()),
        "COMMUNITY_DEPS_JAR": str(Path(args.comm_deps).resolve()),
        "STAGE2_OUT_DIR": str(out_dir),
    })
    subprocess.run([sys.executable, str(repo / "benchmarks/run_stage2_ci_and_redteam.py")], env=env, check=True)

    if args.skip_bench:
        return

    # 3. Run Stage 3: Quiescent interleaved median-of-N benchmarks
    subprocess.run(
        [
            sys.executable,
            str(repo / "benchmarks/run_interleaved_bench.py"),
            "--root", str(repo),
            "--fasttlc", str(Path(args.fasttlc).resolve()),
            "--everystate", args.everystate,
            "--tla2tools", str(Path(args.tla2tools).resolve()),
            "--comm-deps", str(Path(args.comm_deps).resolve()),
            "--runs", str(args.runs),
            "--out", str(out_dir / "stage3_benchmark.json"),
        ],
        check=True,
    )


if __name__ == "__main__":
    main()
