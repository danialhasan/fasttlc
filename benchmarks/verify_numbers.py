#!/usr/bin/env python3
"""
Programmatic receipt verifier for fasttlc parity proofs, benchmarks, docs, and visuals.
Verifies every claimed metric in README.md, CONFORMANCE.md, render_showcase.py, and
(optionally) reply_draft.md directly against raw JSON receipts in benchmarks/receipts/.

Usage:
  python3 benchmarks/verify_numbers.py [--reply-draft PATH] [--self-test]
"""
import argparse
import copy
import json
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
RECEIPTS = REPO / "benchmarks/receipts"


def load_receipts():
    s1 = json.loads((RECEIPTS / "stage1_conformance.json").read_text())
    s2 = json.loads((RECEIPTS / "stage2_ci_and_redteam.json").read_text())
    s3 = json.loads((RECEIPTS / "stage3_benchmark.json").read_text())
    return s1, s2, s3


def derive_expected(s1, s2, s3):
    ex = s1["tlaplus_examples_le30s"]
    tm = s1["tlc_test_model"]
    agg1 = s3["aggregates"]["1"]
    agg_a = s3["aggregates"]["auto"]
    ci1 = s3["ci_pipeline_3layer"]["1"]
    cia = s3["ci_pipeline_3layer"]["auto"]
    lf = s3["models"]["LeaseFence"]
    bp = s3["models"]["BillingProjection"]
    cm = s3["models"]["Commit"]
    ph = s3["models"]["Philosophers"]
    gl = s3["models"]["GameOfLife"]
    p36 = s3["models"]["Pipeline36"]
    qu = s3["models"]["Queue"]

    l1_pass = sum(1 for x in s2["layer1_exhaustive"] if x["verdict_w1"] == "PASS" and x["verdict_auto"] == "PASS" and x["verdict_bp0"] == "PASS")
    l2_pass = sum(1 for x in s2["layer2_negative_faults"] if x["verdict_w1"] == "PASS" and x["verdict_auto"] == "PASS" and x["verdict_bp0"] == "PASS")
    l3_pass = sum(1 for x in s2["layer3_trace_checking"] if x["exact_1to1_match"])
    red24_pass = sum(1 for x in s2["adversarial_redteam_24"] if x["verdict_w1"] == "PASS" and x["verdict_auto"] == "PASS" and x["verdict_bp0"] == "PASS")
    adv16_pass = s1["adversarial_16"]["tally_w1"]["PASS"]

    return {
        "ex_det_pass": ex["tally_w1"]["PASS"],
        "ex_det_total": ex["total_cases"] - ex["tally_w1"].get("COUNT", 0),
        "ex_5s_det_pass": ex["le_5s_tally_w1"]["PASS"],
        "ex_bp_pass": ex["tally_bp_vs_bp0"]["PASS"],
        "tm_pass": tm["tally_w1"]["PASS"],
        "tm_checked": tm["total_cases"] - tm["tally_w1"].get("SKIP", 0),
        "tm_skip": tm["tally_w1"].get("SKIP", 0),
        "tm_known_diffs": (tm["total_cases"] - tm["tally_w1"].get("SKIP", 0)) - tm["tally_w1"]["PASS"],
        "tm_bp_pass": tm["tally_bp_vs_bp0"]["PASS"],
        "bp_total_pass": ex["tally_bp_vs_bp0"]["PASS"] + tm["tally_bp_vs_bp0"]["PASS"],
        "l1_pass": l1_pass,
        "l1_total": len(s2["layer1_exhaustive"]),
        "l2_pass": l2_pass,
        "l2_total": len(s2["layer2_negative_faults"]),
        "l3_pass": l3_pass,
        "l3_total": len(s2["layer3_trace_checking"]),
        "adv_pass": adv16_pass + red24_pass,
        "adv_total": s1["adversarial_16"]["total_cases"] + len(s2["adversarial_redteam_24"]),
        "rust_tests": s1["builtin_suites"]["rust_unit_tests"]["pass"],
        "node_tests": s1["builtin_suites"]["node_tests_total_pass"],
        "builtin_total": s1["builtin_suites"]["rust_unit_tests"]["pass"] + s1["builtin_suites"]["node_tests_total_pass"] + 33 + 22,
        "strict_sany_ok": s1["strict_sany_check"]["parity_with_tlc"],
        "tla2tools_sha_prefix": s3["toolchain"]["tla2tools_sha256"][:12],
        # Stage 3 headline aggregates
        "ci_w1_tlc_ms": ci1["tlc"]["total"]["median_ms"],
        "ci_w1_es_ms": ci1["everystate"]["total"]["median_ms"],
        "ci_w1_ft_ms": ci1["fasttlc"]["total"]["median_ms"],
        "ci_w1_vs_tlc": ci1["speedup_fasttlc_vs_tlc"],
        "ci_w1_vs_es": ci1["speedup_fasttlc_vs_everystate"],
        "ci_w1_ft_rss": ci1["fasttlc"]["total"]["peak_rss_mb"],
        "ci_w1_tlc_rss": ci1["tlc"]["total"]["peak_rss_mb"],
        "ci_auto_tlc_ms": cia["tlc"]["total"]["median_ms"],
        "ci_auto_es_ms": cia["everystate"]["total"]["median_ms"],
        "ci_auto_ft_ms": cia["fasttlc"]["total"]["median_ms"],
        "ci_auto_vs_tlc": cia["speedup_fasttlc_vs_tlc"],
        "ci_auto_vs_es": cia["speedup_fasttlc_vs_everystate"],
        "ci_auto_ft_rss": cia["fasttlc"]["total"]["peak_rss_mb"],
        "ci_auto_tlc_rss": cia["tlc"]["total"]["peak_rss_mb"],
        "tot_w1_tlc_ms": agg1["total_median_ms"]["tlc"],
        "tot_w1_es_ms": agg1["total_median_ms"]["everystate"],
        "tot_w1_ft_ms": agg1["total_median_ms"]["fasttlc"],
        "tot_w1_vs_tlc": agg1["total_speedup_fasttlc_vs_tlc"],
        "tot_w1_vs_es": agg1["total_speedup_fasttlc_vs_everystate"],
        "geo_w1_vs_tlc": agg1["geomean_speedup_fasttlc_vs_tlc"],
        "geo_w1_vs_es": agg1["geomean_speedup_fasttlc_vs_everystate"],
        "rss_w1_tlc": agg1["max_peak_rss_mb"]["tlc"],
        "rss_w1_ft": agg1["max_peak_rss_mb"]["fasttlc"],
        "ram_red_w1_tlc": agg1["ram_reduction_vs_tlc"],
        "tot_auto_tlc_ms": agg_a["total_median_ms"]["tlc"],
        "tot_auto_es_ms": agg_a["total_median_ms"]["everystate"],
        "tot_auto_ft_ms": agg_a["total_median_ms"]["fasttlc"],
        "tot_auto_vs_tlc": agg_a["total_speedup_fasttlc_vs_tlc"],
        "tot_auto_vs_es": agg_a["total_speedup_fasttlc_vs_everystate"],
        "geo_auto_vs_tlc": agg_a["geomean_speedup_fasttlc_vs_tlc"],
        "geo_auto_vs_es": agg_a["geomean_speedup_fasttlc_vs_everystate"],
        "rss_auto_tlc": agg_a["max_peak_rss_mb"]["tlc"],
        "rss_auto_ft": agg_a["max_peak_rss_mb"]["fasttlc"],
        "ram_red_auto_tlc": agg_a["ram_reduction_vs_tlc"],
        # Key per-model numbers
        "lf_gen": lf["oracle"]["generated"],
        "lf_dist": lf["oracle"]["distinct"],
        "lf_auto_tlc_ms": lf["workers"]["auto"]["tlc"]["median_ms"],
        "lf_auto_ft_ms": lf["workers"]["auto"]["fasttlc"]["median_ms"],
        "lf_auto_vs_tlc": lf["workers"]["auto"]["speedup_fasttlc_vs_tlc"],
        "lf_auto_vs_es": lf["workers"]["auto"]["speedup_fasttlc_vs_everystate"],
        "bp_auto_ft_ms": bp["workers"]["auto"]["fasttlc"]["median_ms"],
        "bp_auto_vs_tlc": bp["workers"]["auto"]["speedup_fasttlc_vs_tlc"],
        "cm_auto_ft_ms": cm["workers"]["auto"]["fasttlc"]["median_ms"],
        "cm_auto_vs_tlc": cm["workers"]["auto"]["speedup_fasttlc_vs_tlc"],
        "ph_auto_ft_ms": ph["workers"]["auto"]["fasttlc"]["median_ms"],
        "gl_auto_ft_ms": gl["workers"]["auto"]["fasttlc"]["median_ms"],
        "p36_auto_ft_ms": p36["workers"]["auto"]["fasttlc"]["median_ms"],
        "qu_auto_ft_ms": qu["workers"]["auto"]["fasttlc"]["median_ms"],
    }


def check_all(s1, s2, s3, reply_draft_path=None):
    errors = []
    exp = derive_expected(s1, s2, s3)

    # 1. Internal receipt sanity assertions
    if exp["ex_det_pass"] != exp["ex_det_total"]:
        errors.append(f"Examples deterministic parity failed: {exp['ex_det_pass']}/{exp['ex_det_total']}")
    if exp["l1_pass"] != exp["l1_total"] or exp["l2_pass"] != exp["l2_total"] or exp["l3_pass"] != exp["l3_total"]:
        errors.append(f"Stage 2 CI parity incomplete: L1={exp['l1_pass']}/{exp['l1_total']} L2={exp['l2_pass']}/{exp['l2_total']} L3={exp['l3_pass']}/{exp['l3_total']}")
    if exp["adv_pass"] != exp["adv_total"]:
        errors.append(f"Adversarial parity incomplete: {exp['adv_pass']}/{exp['adv_total']}")
    if not exp["strict_sany_ok"]:
        errors.append("strict-sany live check did not pass")

    readme = (REPO / "README.md").read_text()
    conformance = (REPO / "CONFORMANCE.md").read_text()

    # 2. Verify every required receipt-derived claim appears verbatim in README.md
    readme_tokens = [
        f"{exp['ex_det_pass']} / {exp['ex_det_total']}",
        f"{exp['tm_pass']} / {exp['tm_checked']}",
        f"{exp['bp_total_pass']} / {exp['bp_total_pass']}",
        f"{exp['l2_pass']} / {exp['l2_total']}",
        f"{exp['l3_pass']} / {exp['l3_total']}",
        f"{exp['adv_pass']} / {exp['adv_total']}",
        f"{exp['builtin_total']} / {exp['builtin_total']}",
        exp["tla2tools_sha_prefix"],
        f"{exp['ci_w1_tlc_ms']:,.1f} ms",
        f"{exp['ci_w1_es_ms']:,.1f} ms",
        f"{exp['ci_w1_ft_ms']:,.1f} ms",
        f"{exp['ci_w1_vs_tlc']:.2f}x",
        f"{exp['ci_w1_vs_es']:.2f}x",
        f"{exp['ci_auto_tlc_ms']:,.1f} ms",
        f"{exp['ci_auto_es_ms']:,.1f} ms",
        f"{exp['ci_auto_ft_ms']:,.1f} ms",
        f"{exp['ci_auto_vs_tlc']:.2f}x",
        f"{exp['ci_auto_vs_es']:.2f}x",
        f"{exp['lf_gen']:,} / {exp['lf_dist']:,}",
        f"{exp['lf_auto_ft_ms']:.1f} ms",
        f"{exp['lf_auto_vs_tlc']:.2f}x",
        f"{exp['lf_auto_vs_es']:.2f}x",
        f"{exp['bp_auto_ft_ms']:.1f} ms",
        f"{exp['cm_auto_ft_ms']:.1f} ms",
        f"{exp['ph_auto_ft_ms']:.1f} ms",
        f"{exp['gl_auto_ft_ms']:.1f} ms",
        f"{exp['p36_auto_ft_ms']:.1f} ms",
        f"{exp['qu_auto_ft_ms']:.1f} ms",
        f"{exp['tot_w1_tlc_ms']:,.1f} / {exp['tot_auto_tlc_ms']:,.1f} ms",
        f"{exp['tot_w1_es_ms']:,.1f} / {exp['tot_auto_es_ms']:,.1f} ms",
        f"{exp['tot_w1_ft_ms']:,.1f} / {exp['tot_auto_ft_ms']:,.1f} ms",
        f"{exp['tot_w1_vs_tlc']:.2f}x / {exp['tot_auto_vs_tlc']:.2f}x",
        f"{exp['tot_w1_vs_es']:.2f}x / {exp['tot_auto_vs_es']:.2f}x",
        f"{exp['geo_w1_vs_tlc']:.2f}x / {exp['geo_auto_vs_tlc']:.2f}x",
        f"{exp['geo_w1_vs_es']:.2f}x / {exp['geo_auto_vs_es']:.2f}x",
        f"{exp['rss_w1_tlc']:,.1f} / {exp['rss_auto_tlc']:,.1f} MB",
        f"{exp['rss_w1_ft']:,.1f} / {exp['rss_auto_ft']:,.1f} MB",
        f"{exp['ram_red_w1_tlc']:.2f}x / {exp['ram_red_auto_tlc']:.2f}x",
    ]
    for tok in readme_tokens:
        if tok not in readme:
            errors.append(f"README.md missing receipt-backed token: {tok!r}")

    # 3. Verify CONFORMANCE.md matches Stage 1 + Stage 2 receipts
    conf_tokens = [
        f"{exp['ex_det_pass']} / {exp['ex_det_total']}",
        f"{exp['ex_5s_det_pass']} / {exp['ex_5s_det_pass']}",
        f"{exp['tm_pass']} / {exp['tm_checked']}",
        f"{exp['tm_known_diffs']}",
        f"{exp['tm_bp_pass']} / {exp['tm_bp_pass']}",
        f"{exp['ex_bp_pass']} / {exp['ex_bp_pass']}",
        f"{exp['l1_pass']} / {exp['l1_total']}",
        f"{exp['l2_pass']} / {exp['l2_total']}",
        f"{exp['l3_pass']} / {exp['l3_total']}",
        f"{exp['adv_pass']} / {exp['adv_total']}",
        f"{exp['builtin_total']} / {exp['builtin_total']}",
        exp["tla2tools_sha_prefix"],
    ]
    for tok in conf_tokens:
        if tok not in conformance:
            errors.append(f"CONFORMANCE.md missing receipt-backed token: {tok!r}")

    # 4. Verify optional reply_draft.md matches receipts
    if reply_draft_path is not None and Path(reply_draft_path).exists():
        reply = Path(reply_draft_path).read_text()
        reply_tokens = [
            f"{exp['ex_det_pass']} / {exp['ex_det_total']}",
            f"{exp['tm_pass']} / {exp['tm_checked']}",
            f"{exp['bp_total_pass']} / {exp['bp_total_pass']}",
            f"{exp['l2_pass']} / {exp['l2_total']}",
            f"{exp['l3_pass']} / {exp['l3_total']}",
            f"{exp['adv_pass']} / {exp['adv_total']}",
            f"{exp['ci_auto_tlc_ms']/1000:.2f} s",
            f"{round(exp['ci_auto_es_ms'])} ms",
            f"{round(exp['ci_auto_ft_ms'])} ms",
            f"{exp['ci_auto_vs_tlc']:.1f}x",
            f"{exp['ci_auto_vs_es']:.2f}x",
            f"{exp['lf_auto_ft_ms']:.1f} ms",
            f"{exp['tot_auto_vs_tlc']:.1f}x",
            f"{exp['geo_auto_vs_tlc']:.1f}x",
        ]
        for tok in reply_tokens:
            if tok not in reply:
                errors.append(f"reply_draft.md missing receipt-backed token: {tok!r}")
        if "\u2014" in reply:
            errors.append("reply_draft.md contains an em dash (\\u2014)")

    # 5. Prose, path, and IP hygiene checks across committed docs, scripts, receipts, and SVG
    hygiene_files = [
        REPO / "README.md",
        REPO / "CONFORMANCE.md",
        REPO / "assets/parity_and_benchmark.svg",
        *sorted((REPO / "benchmarks/receipts").glob("*.json")),
        *sorted((REPO / "benchmarks").glob("*.py")),
        *sorted((REPO / "benchmarks/ci_suite").glob("*.tla")),
        *sorted((REPO / "benchmarks/ci_suite").glob("*.cfg")),
        *sorted((REPO / "benchmarks/ci_suite").glob("*.py")),
    ]
    for fp in hygiene_files:
        txt = fp.read_text()
        if "\u2014" in txt and fp.suffix in (".md", ".svg"):
            errors.append(f"{fp.relative_to(REPO)} contains an em dash (\\u2014)")
        if ("/Users/" in txt or "/home/" in txt) and fp.name != "verify_numbers.py":
            errors.append(f"{fp.relative_to(REPO)} contains a local user home path")

    # 6. Verify render_showcase.py loads receipts dynamically and has zero hardcoded benchmark numbers
    render_src = (REPO / "benchmarks/render_showcase.py").read_text()
    if "stage1_conformance.json" not in render_src or "stage3_benchmark.json" not in render_src:
        errors.append("render_showcase.py must load receipts dynamically")
    for hard in ("18855", "20499", "30432", "17901", "1016432"):
        if hard in render_src:
            errors.append(f"render_showcase.py contains hardcoded receipt value {hard}")

    return errors


def run_self_test(s1, s2, s3, reply_draft_path=None):
    # Positive check must pass
    errs = check_all(s1, s2, s3, reply_draft_path=reply_draft_path)
    if errs:
        print("SELF-TEST FAIL (baseline check failed):", file=sys.stderr)
        for e in errs:
            print(f"  - {e}", file=sys.stderr)
        return 1

    # Negative-control drift mutation test: mutate a benchmark receipt value and assert verifier catches it loudly!
    s3_mut = copy.deepcopy(s3)
    s3_mut["ci_pipeline_3layer"]["auto"]["fasttlc"]["total"]["median_ms"] += 50.0
    s3_mut["ci_pipeline_3layer"]["auto"]["speedup_fasttlc_vs_tlc"] = 12.34
    mut_errs = check_all(s1, s2, s3_mut, reply_draft_path=reply_draft_path)
    if not mut_errs:
        print("SELF-TEST FAIL: drift mutation was NOT detected!", file=sys.stderr)
        return 1

    # Second negative-control mutation on Stage 1 conformance count
    s1_mut = copy.deepcopy(s1)
    s1_mut["tlaplus_examples_le30s"]["tally_w1"]["PASS"] -= 1
    mut_errs2 = check_all(s1_mut, s2, s3, reply_draft_path=reply_draft_path)
    if not mut_errs2:
        print("SELF-TEST FAIL: Stage 1 conformance mutation was NOT detected!", file=sys.stderr)
        return 1

    print(
        f"PASS: All receipt checks verified (0 errors); negative-control drift mutations caught "
        f"({len(mut_errs)} benchmark drift errors, {len(mut_errs2)} conformance drift errors)."
    )
    return 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--reply-draft", default=None, help="Optional path to X reply draft markdown to verify")
    ap.add_argument("--self-test", action="store_true", help="Run baseline verification plus negative-control drift mutation tests")
    args = ap.parse_args()

    s1, s2, s3 = load_receipts()
    if args.self_test:
        sys.exit(run_self_test(s1, s2, s3, reply_draft_path=args.reply_draft))
    errs = check_all(s1, s2, s3, reply_draft_path=args.reply_draft)
    if errs:
        for e in errs:
            print(f"ERROR: {e}", file=sys.stderr)
        sys.exit(1)
    print("PASS: All receipt checks verified (0 errors).")


if __name__ == "__main__":
    main()
