#!/usr/bin/env python3
"""
Quiescent Interleaved Head-to-Head CI Benchmark:
  Base Java TLC 2.20 vs Upstream Rust everystate 0.4.6 vs fasttlc (BP=0 & default)

Measures cold-process wall-clock time (ms) and peak RSS (MB via /usr/bin/time -v)
with median-of-N (default 5), IQR, min, max, and fail-closed 1:1 parity checks.
"""
import argparse
import hashlib
import json
import math
import os
import platform
import re
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_rss_mb(stderr_text):
    # GNU /usr/bin/time -v prints: "Maximum resident set size (kbytes): 12345"
    m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", stderr_text)
    if m:
        return round(int(m.group(1)) / 1024.0, 2)
    # BSD /usr/bin/time -l prints bytes
    m2 = re.search(r"(\d+)\s+maximum resident set size", stderr_text)
    if m2:
        return round(int(m2.group(1)) / (1024.0 * 1024.0), 2)
    return 0.0


def parse_tlc_stats(out, code):
    non_prog = "\n".join(l for l in out.splitlines() if not l.startswith("Progress"))
    m = None
    for match in re.finditer(r"(\d+) states generated, (\d+) distinct states found, (\d+) states left on queue\.", non_prog):
        m = match
    depth_m = None
    for match in re.finditer(r"The depth of the complete state graph search is (\d+)\.", out):
        depth_m = match
    kind = f"other:{code}"
    inv_m = re.search(r"Invariant (\S+) is violated", out)
    if "No error has been found" in out:
        kind = "ok"
    elif inv_m:
        kind = f"invariant:{inv_m.group(1)}"
    elif "Deadlock reached" in out:
        kind = "deadlock"
    elif re.search(r"Temporal propert(ies|y) .*(were|was) violated", out):
        kind = "liveness"
    return {
        "kind": kind,
        "exit": code,
        "generated": int(m.group(1)) if m else None,
        "distinct": int(m.group(2)) if m else None,
        "depth": int(depth_m.group(1)) if depth_m else None,
    }


def run_timed(cmd, cwd, env_extra=None, timeout_s=180):
    env = os.environ.copy()
    env["JAVA_TOOL_OPTIONS"] = ""
    if env_extra:
        env.update(env_extra)
    time_bin = "/usr/bin/time"
    if platform.system() == "Linux" and os.path.exists(time_bin):
        full_cmd = [time_bin, "-v"] + cmd
    elif platform.system() == "Darwin" and os.path.exists(time_bin):
        full_cmd = [time_bin, "-l"] + cmd
    else:
        full_cmd = cmd
    t0 = time.perf_counter()
    p = subprocess.run(
        full_cmd,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        errors="replace",
        timeout=timeout_s,
    )
    wall_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    rss_mb = parse_rss_mb(p.stderr)
    return {
        "wall_ms": wall_ms,
        "rss_mb": rss_mb,
        "code": p.returncode,
        "out": p.stdout,
        "err": p.stderr,
    }


def summarize_samples(wall_list, rss_list):
    s = sorted(wall_list)
    n = len(s)
    med = round(statistics.median(s), 2)
    q1 = round(s[n // 4], 2)
    q3 = round(s[(3 * n) // 4], 2)
    return {
        "samples_ms": wall_list,
        "median_ms": med,
        "mean_ms": round(statistics.mean(s), 2),
        "min_ms": s[0],
        "p25_ms": q1,
        "p75_ms": q3,
        "iqr_ms": round(q3 - q1, 2),
        "max_ms": s[-1],
        "peak_rss_mb": round(max(rss_list), 2),
        "median_rss_mb": round(statistics.median(rss_list), 2),
    }


def build_engine_cmd(arm, spec, cfg, workers, bins):
    cwd = os.path.dirname(spec)
    meta = None
    env_extra = {}
    if arm == "tlc":
        meta = tempfile.mkdtemp(prefix="tlcbench-")
        cp = f"{bins['tla2tools']}:{bins['comm_deps']}"
        cmd = [
            "java",
            "-Xlog:os+container=off",
            "-XX:+UseParallelGC",
            "-Xmx4g",
            "-Xss16m",
            "-cp",
            cp,
            "tlc2.TLC",
            "-workers",
            str(workers),
            "-lncheck",
            "final",
            "-metadir",
            meta,
            "-config",
            os.path.basename(cfg),
            os.path.basename(spec),
        ]
    elif arm == "everystate":
        cmd = [bins["everystate"], "-workers", str(workers), "-lncheck", "final", "-config", os.path.basename(cfg), os.path.basename(spec)]
    elif arm == "fasttlc_bp0":
        cmd = [bins["fasttlc"], "-workers", str(workers), "-lncheck", "final", "-config", os.path.basename(cfg), os.path.basename(spec)]
        env_extra["EVERYSTATE_BITPACK"] = "0"
    elif arm == "fasttlc":
        cmd = [bins["fasttlc"], "-workers", str(workers), "-lncheck", "final", "-config", os.path.basename(cfg), os.path.basename(spec)]
    else:
        raise ValueError(arm)
    return cmd, cwd, env_extra, meta


def run_ci_pipeline_once(arm, workers, root, bins):
    ci_dir = root / "benchmarks/ci_suite"
    models_dir = root / "benchmarks/models"
    traces = json.loads((ci_dir / "traces/manifest.json").read_text())

    layer1_jobs = [
        ("LeaseFence", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence.cfg"), "ok"),
        ("BillingProjection", str(ci_dir / "BillingProjection.tla"), str(ci_dir / "BillingProjection.cfg"), "ok"),
        ("Pipeline36", str(models_dir / "Pipeline36/Pipeline36.tla"), str(models_dir / "Pipeline36/Pipeline36.cfg"), "ok"),
    ]
    layer2_jobs = [
        ("LeaseFence_NoFence", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_NoFence.cfg"), "invariant:NoSplitBrainWrite"),
        ("LeaseFence_NoWakeStopFence", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_NoWakeStopFence.cfg"), "invariant:WakeStopConsistency"),
        ("LeaseFence_StaleEpoch", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_StaleEpoch.cfg"), "invariant:MonotonicDbEpoch"),
        ("LeaseFence_DroppedGuard", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_DroppedGuard.cfg"), "invariant:ReleaseOnlyByOwner"),
        ("LeaseFence_DeadlockBug", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_DeadlockBug.cfg"), "deadlock"),
        ("LeaseFence_TypeViolation", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_TypeViolation.cfg"), "invariant:TypeOK"),
        ("LeaseFence_LivenessStarvation", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_LivenessStarvation.cfg"), "liveness"),
        ("BillingProjection_DupBug", str(ci_dir / "BillingProjection.tla"), str(ci_dir / "BillingProjection_DupBug.cfg"), "invariant:IdempotentApply"),
        ("Store_NoLostUpdates", str(models_dir / "Store/Store.tla"), str(models_dir / "Store/Store.cfg"), "invariant:NoLostUpdates"),
    ]

    l1_ms, l2_ms, l3_ms = 0.0, 0.0, 0.0
    max_rss = 0.0

    for name, spec, cfg, exp_kind in layer1_jobs:
        cmd, cwd, env_extra, meta = build_engine_cmd(arm, spec, cfg, workers, bins)
        try:
            r = run_timed(cmd, cwd, env_extra=env_extra)
        finally:
            if meta:
                shutil.rmtree(meta, ignore_errors=True)
        st = parse_tlc_stats(r["out"], r["code"])
        if st["kind"] != exp_kind:
            raise RuntimeError(f"CI L1 parity fail on {arm} {name}: got {st['kind']} != {exp_kind}")
        l1_ms += r["wall_ms"]
        max_rss = max(max_rss, r["rss_mb"])

    for name, spec, cfg, exp_kind in layer2_jobs:
        cmd, cwd, env_extra, meta = build_engine_cmd(arm, spec, cfg, workers, bins)
        try:
            r = run_timed(cmd, cwd, env_extra=env_extra)
        finally:
            if meta:
                shutil.rmtree(meta, ignore_errors=True)
        st = parse_tlc_stats(r["out"], r["code"])
        if st["kind"] != exp_kind:
            raise RuntimeError(f"CI L2 parity fail on {arm} {name}: got {st['kind']} != {exp_kind}")
        l2_ms += r["wall_ms"]
        max_rss = max(max_rss, r["rss_mb"])

    for item in traces:
        if arm == "tlc":
            meta = tempfile.mkdtemp(prefix="tlctrace-")
            try:
                cmd = [
                    "java", "-Xlog:os+container=off", "-XX:+UseParallelGC", "-Xmx4g",
                    "-cp", f"{bins['tla2tools']}:{bins['comm_deps']}", "tlc2.TLC",
                    "-deadlock", "-workers", "1", "-metadir", meta,
                    "-config", str(ci_dir / item["tlc_cfg"]), str(ci_dir / "LeaseFenceTrace.tla"),
                ]
                r = run_timed(cmd, str(ci_dir))
            finally:
                shutil.rmtree(meta, ignore_errors=True)
            st = parse_tlc_stats(r["out"], r["code"])
            ok = r["code"] == 0 and st["kind"] == "ok" and st["generated"] not in (0, None)
            if ok != item["expected_conform"]:
                raise RuntimeError(f"CI L3 TLC fail on {item['name']}: code={r['code']} ok={ok}")
        else:
            b = bins["everystate"] if arm == "everystate" else bins["fasttlc"]
            env_extra = {"EVERYSTATE_BITPACK": "0"} if arm == "fasttlc_bp0" else {}
            cmd = [b, "conform", "-json", "-trace", str(ci_dir / item["jsonl"]), "-config", str(ci_dir / "LeaseFence.cfg"), str(ci_dir / "LeaseFence.tla")]
            r = run_timed(cmd, str(ci_dir), env_extra=env_extra)
            ok = r["code"] == 0
            if ok != item["expected_conform"]:
                raise RuntimeError(f"CI L3 {arm} fail on {item['name']}: code={r['code']}")
        l3_ms += r["wall_ms"]
        max_rss = max(max_rss, r["rss_mb"])

    return {
        "layer1_ms": round(l1_ms, 2),
        "layer2_ms": round(l2_ms, 2),
        "layer3_ms": round(l3_ms, 2),
        "total_ms": round(l1_ms + l2_ms + l3_ms, 2),
        "peak_rss_mb": round(max_rss, 2),
    }


def main():
    default_root = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=str(default_root))
    ap.add_argument("--fasttlc", default=str(default_root / "target/release/fasttlc"))
    ap.add_argument("--everystate", default="everystate")
    ap.add_argument("--tla2tools", default=str(default_root / "refs/tla2tools.jar"))
    ap.add_argument("--comm-deps", default=str(default_root / "refs/CommunityModules-deps.jar"))
    ap.add_argument("--runs", type=int, default=5)
    ap.add_argument("--out", default=str(default_root / "benchmarks/receipts/stage3_benchmark.json"))
    args = ap.parse_args()

    root = Path(args.root)
    bins = {
        "fasttlc": args.fasttlc,
        "everystate": args.everystate,
        "tla2tools": args.tla2tools,
        "comm_deps": args.comm_deps,
    }

    cpu_model = "unknown"
    try:
        for line in open("/proc/cpuinfo"):
            if line.startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    except Exception:
        cpu_model = platform.processor() or "unknown"

    mem_gb = None
    try:
        for line in open("/proc/meminfo"):
            if line.startswith("MemTotal:"):
                mem_gb = round(int(line.split()[1]) / (1024 * 1024), 1)
                break
    except Exception:
        pass

    tlc_help = subprocess.run(["java", "-Xlog:os+container=off", "-cp", args.tla2tools, "tlc2.TLC", "-h"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout
    tlc_ver = next((l.strip() for l in tlc_help.splitlines() if "Version" in l), "TLC 2.20")
    java_ver = subprocess.run(["java", "-Xlog:os+container=off", "-version"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout.splitlines()[0].strip()

    models = [
        {"name": "LeaseFence", "category": "ci-lease-750k+", "bitpack_eligible": True, "tla": str(root / "benchmarks/ci_suite/LeaseFence.tla"), "cfg": str(root / "benchmarks/ci_suite/LeaseFence.cfg")},
        {"name": "BillingProjection", "category": "ci-ledger-general", "bitpack_eligible": False, "tla": str(root / "benchmarks/ci_suite/BillingProjection.tla"), "cfg": str(root / "benchmarks/ci_suite/BillingProjection.cfg")},
        {"name": "Commit", "category": "distributed-2pc", "bitpack_eligible": True, "tla": str(root / "benchmarks/models/Commit/Commit.tla"), "cfg": str(root / "benchmarks/models/Commit/Commit.cfg")},
        {"name": "Philosophers", "category": "concurrency-except", "bitpack_eligible": True, "tla": str(root / "benchmarks/models/Philosophers/Philosophers.tla"), "cfg": str(root / "benchmarks/models/Philosophers/Philosophers.cfg")},
        {"name": "GameOfLife", "category": "compute-heavy", "bitpack_eligible": True, "tla": str(root / "benchmarks/models/GameOfLife/GameOfLife.tla"), "cfg": str(root / "benchmarks/models/GameOfLife/GameOfLife.cfg")},
        {"name": "Pipeline36", "category": "36var-safety+liveness", "bitpack_eligible": True, "tla": str(root / "benchmarks/models/Pipeline36/Pipeline36.tla"), "cfg": str(root / "benchmarks/models/Pipeline36/Pipeline36.cfg")},
        {"name": "Queue", "category": "sequences+constraint", "bitpack_eligible": True, "tla": str(root / "benchmarks/models/Queue/Queue.tla"), "cfg": str(root / "benchmarks/models/Queue/Queue.cfg")},
    ]

    arms = ["tlc", "everystate", "fasttlc_bp0", "fasttlc"]
    worker_modes = ["1", "auto"]
    results = {}

    for m in models:
        print(f"\n=== Benchmarking {m['name']} ({m['category']}) ===", flush=True)
        oracle = None
        m_res = {"category": m["category"], "bitpack_eligible": m["bitpack_eligible"], "workers": {}}
        for w in worker_modes:
            wall_by_arm = {a: [] for a in arms}
            rss_by_arm = {a: [] for a in arms}
            # Interleaved rounds with rotating arm order to defeat drift
            for rnd in range(args.runs):
                order = arms[rnd % len(arms):] + arms[:rnd % len(arms)]
                for arm in order:
                    cmd, cwd, env_extra, meta = build_engine_cmd(arm, m["tla"], m["cfg"], w, bins)
                    try:
                        r = run_timed(cmd, cwd, env_extra=env_extra)
                    finally:
                        if meta:
                            shutil.rmtree(meta, ignore_errors=True)
                    st = parse_tlc_stats(r["out"], r["code"])
                    if st["kind"] != "ok":
                        raise RuntimeError(f"Benchmark parity error on {m['name']} {arm} w={w}: {st}")
                    if oracle is None:
                        oracle = {"generated": st["generated"], "distinct": st["distinct"], "depth": st["depth"]}
                    else:
                        if st["generated"] != oracle["generated"] or st["distinct"] != oracle["distinct"]:
                            raise RuntimeError(f"Count mismatch on {m['name']} {arm} w={w}: {st} vs {oracle}")
                        if w == "1" and st["depth"] != oracle["depth"]:
                            raise RuntimeError(f"Depth mismatch on {m['name']} {arm} w={w}: {st} vs {oracle}")
                    wall_by_arm[arm].append(r["wall_ms"])
                    rss_by_arm[arm].append(r["rss_mb"])
            w_summary = {a: summarize_samples(wall_by_arm[a], rss_by_arm[a]) for a in arms}
            ft_med = w_summary["fasttlc"]["median_ms"]
            w_summary["speedup_fasttlc_vs_tlc"] = round(w_summary["tlc"]["median_ms"] / ft_med, 2)
            w_summary["speedup_fasttlc_vs_everystate"] = round(w_summary["everystate"]["median_ms"] / ft_med, 2)
            w_summary["speedup_bp0_vs_everystate"] = round(w_summary["everystate"]["median_ms"] / w_summary["fasttlc_bp0"]["median_ms"], 2)
            m_res["workers"][w] = w_summary
            print(
                f"  w={w:4s} | TLC={w_summary['tlc']['median_ms']:8.1f}ms ({w_summary['tlc']['peak_rss_mb']:6.1f}MB) "
                f"| ES={w_summary['everystate']['median_ms']:7.1f}ms ({w_summary['everystate']['peak_rss_mb']:5.1f}MB) "
                f"| BP0={w_summary['fasttlc_bp0']['median_ms']:7.1f}ms "
                f"| fasttlc={ft_med:6.1f}ms ({w_summary['fasttlc']['peak_rss_mb']:4.1f}MB) "
                f"| vsTLC={w_summary['speedup_fasttlc_vs_tlc']}x vsES={w_summary['speedup_fasttlc_vs_everystate']}x",
                flush=True,
            )
        m_res["oracle"] = oracle
        results[m["name"]] = m_res

    # Compute aggregates across all 7 models AND across bitpack-eligible 6 models
    aggregates = {}
    for w in worker_modes:
        totals = {a: round(sum(results[m["name"]]["workers"][w][a]["median_ms"] for m in models), 2) for a in arms}
        peak_rss = {a: round(max(results[m["name"]]["workers"][w][a]["peak_rss_mb"] for m in models), 2) for a in arms}
        geomean_vs_tlc = round(math.exp(statistics.mean(math.log(results[m["name"]]["workers"][w]["tlc"]["median_ms"] / results[m["name"]]["workers"][w]["fasttlc"]["median_ms"]) for m in models)), 2)
        geomean_vs_es = round(math.exp(statistics.mean(math.log(results[m["name"]]["workers"][w]["everystate"]["median_ms"] / results[m["name"]]["workers"][w]["fasttlc"]["median_ms"]) for m in models)), 2)
        geomean_bp0_vs_es = round(math.exp(statistics.mean(math.log(results[m["name"]]["workers"][w]["everystate"]["median_ms"] / results[m["name"]]["workers"][w]["fasttlc_bp0"]["median_ms"]) for m in models)), 2)
        aggregates[w] = {
            "total_median_ms": totals,
            "max_peak_rss_mb": peak_rss,
            "total_speedup_fasttlc_vs_tlc": round(totals["tlc"] / totals["fasttlc"], 2),
            "total_speedup_fasttlc_vs_everystate": round(totals["everystate"] / totals["fasttlc"], 2),
            "total_speedup_bp0_vs_everystate": round(totals["everystate"] / totals["fasttlc_bp0"], 2),
            "geomean_speedup_fasttlc_vs_tlc": geomean_vs_tlc,
            "geomean_speedup_fasttlc_vs_everystate": geomean_vs_es,
            "geomean_speedup_bp0_vs_everystate": geomean_bp0_vs_es,
            "ram_reduction_vs_tlc": round(peak_rss["tlc"] / peak_rss["fasttlc"], 2),
            "ram_reduction_vs_everystate": round(peak_rss["everystate"] / peak_rss["fasttlc"], 2),
        }

    # Full 3-layer CI pipeline benchmark (20 checks: 3 exhaustive + 9 broken faults + 8 traces)
    print("\n=== Full 3-Layer CI Pipeline Benchmark (20 cold-process checks, interleaved median-of-5) ===", flush=True)
    ci_arms = ["tlc", "everystate", "fasttlc"]
    ci_pipeline = {}
    for w in worker_modes:
        samples = {a: [] for a in ci_arms}
        for rnd in range(args.runs):
            order = ci_arms[rnd % len(ci_arms):] + ci_arms[:rnd % len(ci_arms)]
            for arm in order:
                samples[arm].append(run_ci_pipeline_once(arm, w, root, bins))
        w_ci = {}
        for arm in ci_arms:
            w_ci[arm] = {
                "total": summarize_samples([x["total_ms"] for x in samples[arm]], [x["peak_rss_mb"] for x in samples[arm]]),
                "layer1_median_ms": round(statistics.median([x["layer1_ms"] for x in samples[arm]]), 2),
                "layer2_median_ms": round(statistics.median([x["layer2_ms"] for x in samples[arm]]), 2),
                "layer3_median_ms": round(statistics.median([x["layer3_ms"] for x in samples[arm]]), 2),
            }
        w_ci["speedup_fasttlc_vs_tlc"] = round(w_ci["tlc"]["total"]["median_ms"] / w_ci["fasttlc"]["total"]["median_ms"], 2)
        w_ci["speedup_fasttlc_vs_everystate"] = round(w_ci["everystate"]["total"]["median_ms"] / w_ci["fasttlc"]["total"]["median_ms"], 2)
        ci_pipeline[w] = w_ci
        print(
            f"  CI w={w:4s} | TLC={w_ci['tlc']['total']['median_ms']:8.1f}ms (L1={w_ci['tlc']['layer1_median_ms']:.0f}, L2={w_ci['tlc']['layer2_median_ms']:.0f}, L3={w_ci['tlc']['layer3_median_ms']:.0f}) "
            f"| ES={w_ci['everystate']['total']['median_ms']:7.1f}ms "
            f"| fasttlc={w_ci['fasttlc']['total']['median_ms']:6.1f}ms "
            f"| vsTLC={w_ci['speedup_fasttlc_vs_tlc']}x vsES={w_ci['speedup_fasttlc_vs_everystate']}x",
            flush=True,
        )

    out_doc = {
        "schema_version": 1,
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "host": {
            "os": platform.platform(),
            "arch": platform.machine(),
            "cpu_model": cpu_model,
            "vcpus": os.cpu_count(),
            "ram_gb": mem_gb,
        },
        "toolchain": {
            "java_version": java_ver,
            "tlc_version": tlc_ver,
            "tla2tools_sha256": sha256_file(args.tla2tools),
            "everystate_version": subprocess.check_output([args.everystate, "-h"], text=True).splitlines()[0].strip(),
            "fasttlc_version": subprocess.check_output([args.fasttlc, "-h"], text=True).splitlines()[0].strip(),
            "runs_per_cell": args.runs,
        },
        "models": results,
        "aggregates": aggregates,
        "ci_pipeline_3layer": ci_pipeline,
    }
    Path(args.out).write_text(json.dumps(out_doc, indent=2) + "\n")
    print(f"\nWrote benchmark receipt to {args.out}", flush=True)


if __name__ == "__main__":
    main()
