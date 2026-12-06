#!/usr/bin/env python3
"""Stage 2 differential verifier: 3-Layer CI Suite + 24 Cross-Family Adversarial Red-Team Specs."""
import glob
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

DEFAULT_ROOT = Path(__file__).resolve().parent.parent
ROOT = Path(os.environ.get("FASTTLC_ROOT", str(DEFAULT_ROOT)))
FASTTLC = os.environ.get("FASTTLC_BIN", str(ROOT / "target/release/fasttlc"))
TLA2TOOLS = os.environ.get("TLA2TOOLS_JAR", str(ROOT / "refs/tla2tools.jar"))
COMM_DEPS = os.environ.get("COMMUNITY_DEPS_JAR", str(ROOT / "refs/CommunityModules-deps.jar"))
OUT_DIR = Path(os.environ.get("STAGE2_OUT_DIR", str(ROOT / "benchmarks/receipts")))
OUT_DIR.mkdir(parents=True, exist_ok=True)


def run_proc(cmd, cwd, timeout_s=90, env_extra=None):
    env = os.environ.copy()
    env["JAVA_TOOL_OPTIONS"] = ""
    if env_extra:
        env.update(env_extra)
    t0 = time.monotonic()
    try:
        p = subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            timeout=timeout_s,
        )
        return {"code": p.returncode, "out": p.stdout[:2_000_000], "timed_out": False, "ms": round((time.monotonic() - t0) * 1000.0, 2)}
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode("utf-8", errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        return {"code": -1, "out": out[:2_000_000], "timed_out": True, "ms": round((time.monotonic() - t0) * 1000.0, 2)}


def summarise(r):
    if r["timed_out"]:
        return {"kind": "timeout", "exit": -1, "ms": r["ms"]}
    o = r["out"]
    non_prog = "\n".join(l for l in o.splitlines() if not l.startswith("Progress"))
    m = None
    for match in re.finditer(r"(\d+) states generated, (\d+) distinct states found, (\d+) states left on queue\.", non_prog):
        m = match
    depth_m = None
    for match in re.finditer(r"The depth of the complete state graph search is (\d+)\.", o):
        depth_m = match
    code = r["code"]
    kind = f"other:{code}"
    inv_m = re.search(r"Invariant (\S+) is violated", o)
    act_m = re.search(r"Action property (\S+) is violated", o)
    prop_init_m = re.search(r"Property (\S+) is violated by the initial state", o)
    if "No error has been found" in o:
        kind = "ok"
    elif inv_m:
        kind = f"invariant:{inv_m.group(1)}"
    elif "Deadlock reached" in o:
        kind = "deadlock"
    elif act_m:
        kind = f"action-property:{act_m.group(1)}"
    elif prop_init_m:
        kind = f"implied-init:{prop_init_m.group(1)}"
    elif re.search(r"Temporal propert(ies|y) .*(were|was) violated", o):
        kind = "liveness"
    elif re.search(r"Assumption .* is false", o):
        kind = "assumption"
    elif "not completely specified" in o:
        kind = "incomplete"
    elif re.search(r"Parsing or semantic analysis failed|Fatal errors while parsing|\*\*\* Errors:", o):
        kind = "parse-error"
    elif re.search(r"configuration file|The constant parameter|TLC found an error in the config|is not defined in the spec", o, re.I) and not m:
        kind = "config-error"
    elif "Error:" in o:
        kind = "error"
    trace_len = len(re.findall(r"^State \d+: <", o, re.M))
    res = {
        "kind": kind,
        "generated": int(m.group(1)) if m else None,
        "distinct": int(m.group(2)) if m else None,
        "queue": int(m.group(3)) if m else None,
        "depth": int(depth_m.group(1)) if depth_m else None,
        "trace_len": trace_len,
        "exit": code,
        "ms": r["ms"],
    }
    if kind.startswith("other") or kind in ("error", "parse-error", "config-error"):
        err_lines = [l.strip() for l in o.splitlines() if re.search(r"Error|error|Exception|Unknown|Expected|CASE", l)]
        res["tail"] = " | ".join(err_lines[:3])[:300]
    return res


def run_tlc(spec, cfg, timeout_s=90, extra_cp=None):
    cwd = os.path.dirname(spec)
    meta = tempfile.mkdtemp(prefix="tlcmeta-")
    try:
        cp = TLA2TOOLS if not extra_cp else f"{TLA2TOOLS}:{extra_cp}"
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
            "1",
            "-lncheck",
            "final",
            "-metadir",
            meta,
            "-config",
            os.path.basename(cfg),
            os.path.basename(spec),
        ]
        raw = run_proc(cmd, cwd, timeout_s=timeout_s)
        s = summarise(raw)
        s["raw_tail"] = "\n".join(raw["out"].splitlines()[-6:])
        return s
    finally:
        shutil.rmtree(meta, ignore_errors=True)


def run_fasttlc(spec, cfg, workers="1", bitpack=True, timeout_s=90):
    cwd = os.path.dirname(spec)
    cmd = [FASTTLC, "-workers", str(workers), "-lncheck", "final", "-config", os.path.basename(cfg), os.path.basename(spec)]
    env_extra = {} if bitpack else {"EVERYSTATE_BITPACK": "0"}
    raw = run_proc(cmd, cwd, timeout_s=timeout_s, env_extra=env_extra)
    s = summarise(raw)
    s["raw_tail"] = "\n".join(raw["out"].splitlines()[-6:])
    return s


def compare_pair(ref, mine, check_counts_on_error=True, workers_auto=False):
    cls = lambda k: k.split(":")[0]
    if ref["kind"] == "timeout":
        return "SKIP"
    if mine["kind"] == "timeout":
        return "TIMEOUT"
    if cls(ref["kind"]) != cls(mine["kind"]):
        return "KIND"
    c = cls(ref["kind"])
    if c == "ok":
        if ref["generated"] != mine["generated"] or ref["distinct"] != mine["distinct"]:
            return "COUNT"
        if not workers_auto and ref["depth"] is not None and mine["depth"] is not None and ref["depth"] != mine["depth"]:
            return "DEPTH"
    elif c in ("invariant", "deadlock", "action-property", "liveness"):
        if not workers_auto and check_counts_on_error:
            if ref["generated"] != mine["generated"] or ref["distinct"] != mine["distinct"]:
                return "COUNT"
        if ref["kind"] != mine["kind"]:
            return "NAME"
        if c in ("invariant", "deadlock", "action-property") and ref["trace_len"] != mine["trace_len"]:
            return "TRACE"
    elif c == "implied-init":
        if ref["kind"] != mine["kind"]:
            return "NAME"
    return "PASS"


def check_spec_all_modes(name, spec, cfg, timeout_s=90):
    ref = run_tlc(spec, cfg, timeout_s=timeout_s, extra_cp=COMM_DEPS)
    ft_w1 = run_fasttlc(spec, cfg, workers="1", bitpack=True, timeout_s=timeout_s)
    ft_auto = run_fasttlc(spec, cfg, workers="auto", bitpack=True, timeout_s=timeout_s)
    ft_bp0 = run_fasttlc(spec, cfg, workers="1", bitpack=False, timeout_s=timeout_s)
    v_w1 = compare_pair(ref, ft_w1, check_counts_on_error=True, workers_auto=False)
    v_auto = compare_pair(ref, ft_auto, check_counts_on_error=False, workers_auto=True)
    v_bp0 = compare_pair(ref, ft_bp0, check_counts_on_error=True, workers_auto=False)
    v_bp_vs_bp0 = compare_pair(ft_bp0, ft_w1, check_counts_on_error=True, workers_auto=False)
    print(
        f"  {name:34s} tlc={ref['kind']:26s} gen={str(ref['generated']):>9s} dist={str(ref['distinct']):>8s} "
        f"| w1={v_w1} auto={v_auto} bp0={v_bp0} ({ref['ms']}ms vs {ft_w1['ms']}ms)",
        flush=True,
    )
    return {
        "name": name,
        "tlc": ref,
        "fasttlc_w1": ft_w1,
        "fasttlc_auto": ft_auto,
        "fasttlc_bp0": ft_bp0,
        "verdict_w1": v_w1,
        "verdict_auto": v_auto,
        "verdict_bp0": v_bp0,
        "verdict_bp_vs_bp0": v_bp_vs_bp0,
    }


def run_trace_checks():
    ci_dir = ROOT / "benchmarks/ci_suite"
    manifest = json.loads((ci_dir / "traces/manifest.json").read_text())
    results = []
    print("\n=== Layer 3: Live Execution Trace Checking (fasttlc conform vs Java TLC 2.20) ===", flush=True)
    for item in manifest:
        jsonl = str(ci_dir / item["jsonl"])
        tlc_cfg = str(ci_dir / item["tlc_cfg"])
        # 1. fasttlc conform -json
        ft_raw = run_proc(
            [FASTTLC, "conform", "-json", "-trace", jsonl, "-config", str(ci_dir / "LeaseFence.cfg"), str(ci_dir / "LeaseFence.tla")],
            cwd=str(ci_dir),
            timeout_s=60,
        )
        ft_json = None
        for line in reversed(ft_raw["out"].splitlines()):
            line = line.strip()
            if line.startswith("{") and line.endswith("}"):
                try:
                    ft_json = json.loads(line)
                    break
                except Exception:
                    pass
        ft_conforms = ft_raw["code"] == 0 and ft_json is not None and ft_json.get("status") == "conforms"
        ft_fail_line = None if ft_conforms else (ft_json.get("line") if ft_json else None)

        # 2. Java TLC LeaseFenceTrace.tla
        meta = tempfile.mkdtemp(prefix="tlctrace-")
        try:
            tlc_raw = run_proc(
                [
                    "java",
                    "-Xlog:os+container=off",
                    "-XX:+UseParallelGC",
                    "-Xmx4g",
                    "-cp",
                    f"{TLA2TOOLS}:{COMM_DEPS}",
                    "tlc2.TLC",
                    "-deadlock",
                    "-workers",
                    "1",
                    "-metadir",
                    meta,
                    "-config",
                    tlc_cfg,
                    str(ci_dir / "LeaseFenceTrace.tla"),
                ],
                cwd=str(ci_dir),
                timeout_s=60,
            )
        finally:
            shutil.rmtree(meta, ignore_errors=True)
        tlc_sum = summarise(tlc_raw)
        # In LeaseFenceTrace (-deadlock + POSTCONDITION TraceAccepted == TLCGet("level") >= Len(TraceLog)):
        # - Valid trace (full or partial): reaches depth == Len(TraceLog) -> exit 0!
        # - Tampered trace failing at line k: max depth reached is k - 1 -> exit 10 (POSTCONDITION violated) and depth + 1 == k!
        tlc_post_violated = "PostCondition TraceAccepted is violated" in tlc_raw["out"] or tlc_raw["code"] == 10
        tlc_init_zero = tlc_sum["generated"] == 0 or bool(re.search(r"(?<!\d)0 states generated", tlc_raw["out"]))
        if tlc_raw["code"] == 0 and tlc_sum["kind"] == "ok" and not tlc_init_zero and not tlc_post_violated:
            tlc_conforms = True
            tlc_fail_line = None
        elif tlc_init_zero:
            tlc_conforms = False
            tlc_fail_line = 1
        elif tlc_post_violated and tlc_sum["depth"] is not None:
            tlc_conforms = False
            tlc_fail_line = tlc_sum["depth"] + 1
        else:
            tlc_conforms = False
            tlc_fail_line = (tlc_sum["depth"] + 1) if tlc_sum["depth"] is not None else tlc_sum["trace_len"]

        expected_exits_ok = (
            (tlc_raw["code"] == 0 and ft_raw["code"] == 0)
            if item["expected_conform"]
            else (tlc_raw["code"] == 10 and ft_raw["code"] == 20)
        )
        exact_match = (
            ft_conforms == tlc_conforms == item["expected_conform"]
            and ft_fail_line == tlc_fail_line == item["expected_fail_line"]
            and expected_exits_ok
        )
        print(
            f"  {item['name']:30s} exp=({item['expected_conform']},{item['expected_fail_line']}) "
            f"tlc=({tlc_conforms},{tlc_fail_line}) ft=({ft_conforms},{ft_fail_line}) "
            f"match={exact_match} ({tlc_raw['ms']}ms vs {ft_raw['ms']}ms)",
            flush=True,
        )
        results.append({
            "name": item["name"],
            "length": item["length"],
            "description": item["description"],
            "expected_conform": item["expected_conform"],
            "expected_fail_line": item["expected_fail_line"],
            "tlc_conforms": tlc_conforms,
            "tlc_fail_line": tlc_fail_line,
            "tlc_kind": tlc_sum["kind"],
            "tlc_exit": tlc_sum["exit"],
            "tlc_ms": tlc_raw["ms"],
            "fasttlc_conforms": ft_conforms,
            "fasttlc_fail_line": ft_fail_line,
            "fasttlc_status": ft_json.get("status") if ft_json else None,
            "fasttlc_exit": ft_raw["code"],
            "fasttlc_ms": ft_raw["ms"],
            "exact_1to1_match": exact_match,
        })
    return results


def main():
    ci_dir = ROOT / "benchmarks/ci_suite"
    models_dir = ROOT / "benchmarks/models"
    red_dir = ROOT / "benchmarks/adversarial_redteam"

    print("=== Layer 1: Exhaustive Concurrent CI Models ===", flush=True)
    layer1_specs = [
        ("LeaseFence", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence.cfg")),
        ("BillingProjection", str(ci_dir / "BillingProjection.tla"), str(ci_dir / "BillingProjection.cfg")),
        ("Commit", str(models_dir / "Commit/Commit.tla"), str(models_dir / "Commit/Commit.cfg")),
        ("Philosophers", str(models_dir / "Philosophers/Philosophers.tla"), str(models_dir / "Philosophers/Philosophers.cfg")),
        ("GameOfLife", str(models_dir / "GameOfLife/GameOfLife.tla"), str(models_dir / "GameOfLife/GameOfLife.cfg")),
        ("Pipeline36", str(models_dir / "Pipeline36/Pipeline36.tla"), str(models_dir / "Pipeline36/Pipeline36.cfg")),
        ("Queue", str(models_dir / "Queue/Queue.tla"), str(models_dir / "Queue/Queue.cfg")),
    ]
    layer1 = [check_spec_all_modes(n, s, c, timeout_s=120) for n, s, c in layer1_specs]

    print("\n=== Layer 2: Deliberately Broken Negative Fault-Injection CI Gates ===", flush=True)
    layer2_specs = [
        ("LeaseFence_NoFence", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_NoFence.cfg")),
        ("LeaseFence_NoWakeStopFence", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_NoWakeStopFence.cfg")),
        ("LeaseFence_StaleEpoch", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_StaleEpoch.cfg")),
        ("LeaseFence_DroppedGuard", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_DroppedGuard.cfg")),
        ("LeaseFence_DeadlockBug", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_DeadlockBug.cfg")),
        ("LeaseFence_TypeViolation", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_TypeViolation.cfg")),
        ("LeaseFence_LivenessStarvation", str(ci_dir / "LeaseFence.tla"), str(ci_dir / "LeaseFence_LivenessStarvation.cfg")),
        ("BillingProjection_DupBug", str(ci_dir / "BillingProjection.tla"), str(ci_dir / "BillingProjection_DupBug.cfg")),
        ("Store_NoLostUpdates", str(models_dir / "Store/Store.tla"), str(models_dir / "Store/Store.cfg")),
    ]
    layer2 = [check_spec_all_modes(n, s, c, timeout_s=60) for n, s, c in layer2_specs]

    layer3 = run_trace_checks()

    print("\n=== Cross-Family Adversarial Red-Team (24 specs: gpt-6.2-astra + claude-fable-5-2) ===", flush=True)
    red_manifest = json.loads((red_dir / "manifest.json").read_text())
    red_results = []
    for item in red_manifest:
        n = item["name"]
        r = check_spec_all_modes(n, str(red_dir / f"{n}.tla"), str(red_dir / f"{n}.cfg"), timeout_s=60)
        r["author_model"] = item["author_model"]
        r["target_surface"] = item["target_surface"]
        red_results.append(r)

    report = {
        "layer1_exhaustive": layer1,
        "layer2_negative_faults": layer2,
        "layer3_trace_checking": layer3,
        "adversarial_redteam_24": red_results,
    }
    (OUT_DIR / "stage2_ci_and_redteam.json").write_text(json.dumps(report, indent=2) + "\n")

    failures = []
    for r in layer1:
        for k in ("verdict_w1", "verdict_auto", "verdict_bp0", "verdict_bp_vs_bp0"):
            if r.get(k) != "PASS":
                failures.append(f"layer1_exhaustive/{r['name']}:{k}={r.get(k)}")
        for arm in ("tlc", "fasttlc_w1", "fasttlc_auto", "fasttlc_bp0"):
            if r[arm].get("kind") != "ok" or r[arm].get("exit") != 0:
                failures.append(f"layer1_exhaustive/{r['name']}:{arm}=({r[arm].get('kind')},exit={r[arm].get('exit')})")
    for r in layer2:
        for k in ("verdict_w1", "verdict_auto", "verdict_bp0", "verdict_bp_vs_bp0"):
            if r.get(k) != "PASS":
                failures.append(f"layer2_negative_faults/{r['name']}:{k}={r.get(k)}")
        ref_kind, ref_exit = r["tlc"].get("kind"), r["tlc"].get("exit")
        if ref_kind == "ok" or ref_exit == 0:
            failures.append(f"layer2_negative_faults/{r['name']}:tlc_expected_failure_got=({ref_kind},exit={ref_exit})")
        for arm in ("fasttlc_w1", "fasttlc_auto", "fasttlc_bp0"):
            if r[arm].get("kind") != ref_kind or r[arm].get("exit") != ref_exit or r[arm].get("exit") == 0:
                failures.append(f"layer2_negative_faults/{r['name']}:{arm}=({r[arm].get('kind')},exit={r[arm].get('exit')})")
    for r in red_results:
        for k in ("verdict_w1", "verdict_auto", "verdict_bp0", "verdict_bp_vs_bp0"):
            if r.get(k) != "PASS":
                failures.append(f"adversarial_redteam_24/{r['name']}:{k}={r.get(k)}")
    for r in layer3:
        if not r.get("exact_1to1_match"):
            failures.append(f"layer3_trace_checking/{r['name']}")
    if failures:
        print(f"\n=== STAGE 2 VERIFICATION FAILED ({len(failures)} mismatches) ===", file=sys.stderr, flush=True)
        for f in failures:
            print(f"  - {f}", file=sys.stderr, flush=True)
        sys.exit(1)
    print("\n=== STAGE 2 VERIFICATION COMPLETE (ALL PASS) ===", flush=True)


if __name__ == "__main__":
    main()
