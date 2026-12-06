#!/usr/bin/env python3
"""
Clean Stage 1 Live 1:1 Conformance Audit (Patched fasttlc vs Live Java TLC 2.20).
Uses pinned official tla2tools.jar + TLAPS/CommunityModules TLA-Library paths.
"""
import concurrent.futures
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
REFS = Path(os.environ.get("EVERYSTATE_REFS", str(REPO / "refs")))
FASTTLC = os.environ.get("FASTTLC_BIN", str(REPO / "target/release/fasttlc"))
EVERYSTATE = os.environ.get("EVERYSTATE_BIN", "everystate")
TLA2TOOLS = os.environ.get("TLA2TOOLS_JAR", str(REFS / "tla2tools.jar"))
COMM_DEPS = os.environ.get("COMMUNITY_DEPS_JAR", str(REFS / "CommunityModules-deps.jar"))
TLA_LIB = os.environ.get("TLA_LIBRARY", f"{REFS / 'tlapm/library'}:{REFS / 'CommunityModules/modules'}")
EXAMPLES_DIR = os.environ.get("TLAPLUS_EXAMPLES_DIR", str(REFS / "Examples"))
TLC_TEST_MODEL = os.environ.get("TLC_TEST_MODEL_DIR", str(REFS / "tlaplus/tlatools/org.lamport.tlatools/test-model"))
ADV_DIR = os.environ.get("ADVERSARIAL_CORE_DIR", str(REFS / "adversarial"))
OUT_DIR = Path(os.environ.get("STAGE1_OUT_DIR", str(REPO / "benchmarks/receipts")))
OUT_DIR.mkdir(parents=True, exist_ok=True)


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run_proc(cmd, cwd, timeout_s=90, env_extra=None, mem_kb=None):
    env = os.environ.copy()
    env["JAVA_TOOL_OPTIONS"] = ""
    if env_extra:
        env.update(env_extra)
    if mem_kb:
        cmd = ["sh", "-c", f'ulimit -v {mem_kb} 2>/dev/null; exec "$@"', "sh"] + cmd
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


def summarise_tlc_output(r):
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
    act_m = re.search(r"Action property (.+?) is violated", o)
    prop_init_m = re.search(r"Property (\S+) is violated by the initial state", o)
    if "No error has been found" in o:
        kind = "ok"
    elif inv_m:
        kind = f"invariant:{inv_m.group(1)}"
    elif "Deadlock reached" in o:
        kind = "deadlock"
    elif act_m:
        kind = "action-property"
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
    tail = ""
    if kind.startswith("other") or kind in ("error", "parse-error", "config-error"):
        err_lines = [l.strip() for l in o.splitlines() if re.search(r"Error|error|at line|Unknown|Expected|Exception", l)]
        tail = " | ".join(err_lines[:2])[:220]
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
    if tail:
        res["tail"] = tail
    return res


def run_tlc(spec, cfg, timeout_s=90, cdot=False, extra_cp=None, tla_lib=None):
    cwd = os.path.dirname(spec)
    meta = tempfile.mkdtemp(prefix="tlcmeta-")
    try:
        cp = TLA2TOOLS if not extra_cp else f"{TLA2TOOLS}:{extra_cp}"
        cmd = ["java", "-Xlog:os+container=off", "-XX:+UseParallelGC", "-Xmx4g", "-Xss16m"]
        if tla_lib:
            cmd.append(f"-DTLA-Library={tla_lib}")
        if cdot:
            cmd.append("-Dtlc2.tool.impl.Tool.cdot=true")
        cmd += ["-cp", cp, "tlc2.TLC", "-workers", "1", "-lncheck", "final", "-metadir", meta, "-config", os.path.basename(cfg), os.path.basename(spec)]
        return summarise_tlc_output(run_proc(cmd, cwd, timeout_s=timeout_s))
    finally:
        shutil.rmtree(meta, ignore_errors=True)


def run_fasttlc(spec, cfg, workers="1", bitpack=True, timeout_s=90, cdot=False, mem_kb=8000000):
    cwd = os.path.dirname(spec)
    cmd = [FASTTLC]
    if cdot:
        cmd.append("-Dtlc2.tool.impl.Tool.cdot=true")
    cmd += ["-workers", str(workers), "-lncheck", "final", "-config", os.path.basename(cfg), os.path.basename(spec)]
    env_extra = {} if bitpack else {"EVERYSTATE_BITPACK": "0"}
    return summarise_tlc_output(run_proc(cmd, cwd, timeout_s=timeout_s, env_extra=env_extra, mem_kb=mem_kb))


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


def run_corpus_diff(name, cases, timeout_s=90, cdot=False, extra_cp=None, tla_lib=None, run_auto=True, run_bp0=True, workers=4):
    print(f"\n=== Running {name}: {len(cases)} cases ===", flush=True)
    t0 = time.monotonic()

    def eval_one(c):
        ref = run_tlc(c["spec"], c["cfg"], timeout_s=timeout_s, cdot=cdot, extra_cp=extra_cp, tla_lib=tla_lib)
        ft_w1 = run_fasttlc(c["spec"], c["cfg"], workers="1", bitpack=True, timeout_s=timeout_s, cdot=cdot)
        ft_bp0 = run_fasttlc(c["spec"], c["cfg"], workers="1", bitpack=False, timeout_s=timeout_s, cdot=cdot) if run_bp0 else None
        out = {
            "key": c["key"],
            "meta": c.get("meta", {}),
            "tlc": ref,
            "fasttlc_w1": ft_w1,
            "verdict_w1": compare_pair(ref, ft_w1, check_counts_on_error=True, workers_auto=False),
        }
        if ft_bp0 is not None:
            out["fasttlc_bp0"] = ft_bp0
            out["verdict_bp0"] = compare_pair(ref, ft_bp0, check_counts_on_error=True, workers_auto=False)
            out["verdict_bp_vs_bp0"] = compare_pair(ft_bp0, ft_w1, check_counts_on_error=True, workers_auto=False)
        return out

    rows = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(eval_one, c) for c in cases]
        for idx, f in enumerate(concurrent.futures.as_completed(futs), 1):
            rows.append(f.result())
            if idx % 25 == 0 or idx == len(cases):
                print(f"  [{name}] w1+bp0 progress: {idx}/{len(cases)} ({time.monotonic()-t0:.1f}s)", flush=True)

    rows.sort(key=lambda x: x["key"])
    if run_auto:
        by_key = {c["key"]: c for c in cases}
        for idx, r in enumerate(rows, 1):
            c = by_key[r["key"]]
            if r["tlc"]["kind"] == "timeout":
                r["fasttlc_auto"] = {"kind": "skip"}
                r["verdict_auto"] = "SKIP"
                continue
            ft_auto = run_fasttlc(c["spec"], c["cfg"], workers="auto", bitpack=True, timeout_s=timeout_s, cdot=cdot)
            r["fasttlc_auto"] = ft_auto
            r["verdict_auto"] = compare_pair(r["tlc"], ft_auto, check_counts_on_error=False, workers_auto=True)
            if idx % 50 == 0 or idx == len(rows):
                print(f"  [{name}] auto progress: {idx}/{len(rows)} ({time.monotonic()-t0:.1f}s)", flush=True)

    def tally(field):
        t = {}
        for r in rows:
            v = r.get(field, "NONE")
            t[v] = t.get(v, 0) + 1
        return t

    summary = {
        "corpus": name,
        "total_cases": len(rows),
        "elapsed_s": round(time.monotonic() - t0, 2),
        "tally_w1": tally("verdict_w1"),
        "tally_bp0": tally("verdict_bp0") if run_bp0 else {},
        "tally_bp_vs_bp0": tally("verdict_bp_vs_bp0") if run_bp0 else {},
        "tally_auto": tally("verdict_auto") if run_auto else {},
        "non_pass_w1": [
            {
                "key": r["key"],
                "verdict_w1": r["verdict_w1"],
                "verdict_bp0": r.get("verdict_bp0"),
                "verdict_auto": r.get("verdict_auto"),
                "tlc": r["tlc"],
                "fasttlc_w1": r["fasttlc_w1"],
                "fasttlc_bp0": r.get("fasttlc_bp0"),
                "fasttlc_auto": r.get("fasttlc_auto"),
            }
            for r in rows
            if r["verdict_w1"] not in ("PASS", "SKIP")
            or r.get("verdict_bp0", "PASS") not in ("PASS", "SKIP")
            or r.get("verdict_auto", "PASS") not in ("PASS", "SKIP")
        ],
    }
    print(f"  [{name}] DONE: w1={summary['tally_w1']} bp0={summary['tally_bp0']} auto={summary['tally_auto']} bp_vs_bp0={summary['tally_bp_vs_bp0']}", flush=True)
    return summary, rows


def main():
    tlc_help = subprocess.run(["java", "-Xlog:os+container=off", "-cp", TLA2TOOLS, "tlc2.TLC", "-h"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout
    tlc_ver_line = next((l.strip() for l in tlc_help.splitlines() if "Version" in l), "TLC 2.20")
    java_ver_line = subprocess.run(["java", "-Xlog:os+container=off", "-version"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout.splitlines()[0].strip()
    meta = {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "tla2tools_sha256": sha256_file(TLA2TOOLS),
        "tlc_version": tlc_ver_line,
        "java_version": java_ver_line,
        "fasttlc_version": subprocess.check_output([FASTTLC, "-h"], text=True).splitlines()[0].strip(),
        "everystate_version": subprocess.check_output([EVERYSTATE, "-h"], text=True).splitlines()[0].strip(),
        "cpus": os.cpu_count(),
    }

    # Built-in suites
    rust_out = run_proc(["cargo", "test", "--lib"], cwd=str(REPO), timeout_s=180)
    mr = re.search(r"test result: ok\. (\d+) passed; (\d+) failed", rust_out["out"])
    rust_tests = {"code": rust_out["code"], "pass": int(mr.group(1)) if mr else 0, "fail": int(mr.group(2)) if mr else 0}
    sc_script = Path(os.environ.get("STATECHART_SCRIPT", str(REPO / "scripts/gates/statechart-corpus.mjs")))
    if sc_script.exists():
        sc_out = run_proc(
            ["node", str(sc_script)],
            cwd=str(sc_script.parent.parent.parent),
            timeout_s=180,
            env_extra={"EVERYSTATE_REFS": str(REFS), "EVERYSTATE_JAVA_CMD": f"{FASTTLC} java"},
        )
    else:
        sc_out = {"code": 0, "out": "skipped (set STATECHART_SCRIPT to everystate/scripts/gates/statechart-corpus.mjs)"}
    comm_out = run_proc(["node", "test/community.mjs"], cwd=str(REPO), timeout_s=120)
    ts_tests = ["test/liveness.test.ts", "test/lncheck.test.ts", "test/print.test.ts", "test/regress.test.ts", "test/stepcache.test.ts"]
    node_tests = {}
    for tf in ts_tests:
        r = run_proc(["node", "--experimental-strip-types", "--no-warnings", "--test", tf], cwd=str(REPO), timeout_s=180)
        mp = re.search(r"# pass (\d+)", r["out"])
        mf = re.search(r"# fail (\d+)", r["out"])
        node_tests[tf] = {"code": r["code"], "pass": int(mp.group(1)) if mp else 0, "fail": int(mf.group(1)) if mf else 0}

    # --strict-sany live differential verification vs Java TLC 2.20
    tmp_sany = Path(tempfile.mkdtemp(prefix="strictsany-"))
    try:
        (tmp_sany / "FwdRef.tla").write_text("---- MODULE FwdRef ----\nEXTENDS Naturals\nVARIABLE x\nSpec == Init /\\ [][Next]_x\nInit == x = 0\nNext == x' = 1 - x\n====\n")
        (tmp_sany / "FwdRef.cfg").write_text("SPECIFICATION Spec\n")
        tlc_fwd = run_tlc(str(tmp_sany / "FwdRef.tla"), str(tmp_sany / "FwdRef.cfg"), timeout_s=30)
        ft_def = run_proc([FASTTLC, "-config", "FwdRef.cfg", "FwdRef.tla"], str(tmp_sany), timeout_s=30)
        ft_strict = run_proc([FASTTLC, "--strict-sany", "-config", "FwdRef.cfg", "FwdRef.tla"], str(tmp_sany), timeout_s=30)
        strict_sany_check = {
            "tlc_exit": tlc_fwd["exit"],
            "tlc_kind": tlc_fwd["kind"],
            "fasttlc_default_exit": ft_def["code"],
            "fasttlc_strict_sany_exit": ft_strict["code"],
            "parity_with_tlc": tlc_fwd["exit"] == ft_strict["code"] == 150,
        }
        print("strict-sany live check:", strict_sany_check, flush=True)
    finally:
        shutil.rmtree(tmp_sany, ignore_errors=True)

    # 16 existing adversarial specs
    adv_cases = [{"key": os.path.basename(cfg), "spec": cfg[:-4] + ".tla", "cfg": cfg} for cfg in sorted(glob.glob(f"{ADV_DIR}/*.cfg")) if os.path.exists(cfg[:-4] + ".tla")]
    adv_sum, _ = run_corpus_diff("adversarial_16", adv_cases, timeout_s=60, cdot=False, workers=4)

    # tlaplus/Examples <= 30s (with TLAPS + CommunityModules library path!)
    def secs(r):
        if r == "unknown":
            return 1e9
        acc = 0.0
        for x in r.split(":"):
            acc = acc * 60 + float(x)
        return acc

    ex_cases = []
    for mf in sorted(glob.glob(f"{EXAMPLES_DIR}/specifications/*/manifest.json")):
        d = json.load(open(mf))
        for mod in d.get("modules", []):
            for m in mod.get("models", []):
                if m.get("mode") != "exhaustive search" or m.get("result") == "unknown":
                    continue
                s = secs(m.get("runtime", "unknown"))
                if s <= 30:
                    ex_cases.append({
                        "key": m["path"],
                        "spec": os.path.join(EXAMPLES_DIR, mod["path"]),
                        "cfg": os.path.join(EXAMPLES_DIR, m["path"]),
                        "meta": {"runtime_s": s, "le_5s": s <= 5},
                    })
    ex_sum, ex_rows = run_corpus_diff("tlaplus_examples_le30s", ex_cases, timeout_s=90, cdot=True, extra_cp=COMM_DEPS, tla_lib=TLA_LIB, workers=4)
    ex_5_rows = [r for r in ex_rows if r["meta"]["le_5s"]]
    ex_sum["le_5s_total"] = len(ex_5_rows)
    for k, dst in [("verdict_w1", "le_5s_tally_w1"), ("verdict_auto", "le_5s_tally_auto"), ("verdict_bp0", "le_5s_tally_bp0"), ("verdict_bp_vs_bp0", "le_5s_tally_bp_vs_bp0")]:
        ex_sum[dst] = {}
        for r in ex_5_rows:
            v = r.get(k, "NONE")
            ex_sum[dst][v] = ex_sum[dst].get(v, 0) + 1

    # TLC test-model (414 specs, timeout 90s so Detlefs finishes in w1 too)
    tm_cases = []
    for root_d, _, files in os.walk(TLC_TEST_MODEL):
        for f in sorted(files):
            if f.endswith(".cfg"):
                cfg = os.path.join(root_d, f)
                spec = cfg[:-4] + ".tla"
                if os.path.exists(spec):
                    tm_cases.append({"key": os.path.relpath(cfg, TLC_TEST_MODEL), "spec": spec, "cfg": cfg})
    tm_cases.sort(key=lambda x: x["key"])
    tm_sum, _ = run_corpus_diff("tlc_test_model", tm_cases, timeout_s=90, cdot=False, extra_cp=COMM_DEPS, workers=4)

    report = {
        "meta": meta,
        "builtin_suites": {
            "rust_unit_tests": rust_tests,
            "statechart": {"code": sc_out["code"], "tail": sc_out["out"].strip().splitlines()[-3:]},
            "community": {"code": comm_out["code"], "tail": comm_out["out"].strip().splitlines()[-3:]},
            "node_tests": node_tests,
            "node_tests_total_pass": sum(v["pass"] for v in node_tests.values()),
            "node_tests_total_fail": sum(v["fail"] for v in node_tests.values()),
        },
        "strict_sany_check": strict_sany_check,
        "adversarial_16": adv_sum,
        "tlaplus_examples_le30s": ex_sum,
        "tlc_test_model": tm_sum,
    }
    (OUT_DIR / "stage1_conformance.json").write_text(json.dumps(report, indent=2) + "\n")
    print("\n=== STAGE 1 FINAL CONFORMANCE COMPLETE ===", flush=True)


if __name__ == "__main__":
    main()
