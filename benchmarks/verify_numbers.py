#!/usr/bin/env python3
"""
Programmatic receipt verifier for fasttlc parity audits, benchmarks, docs, and visuals.
Recomputes every benchmark statistic directly from raw `samples_ms` arrays, validates
Stage 1 and Stage 2 raw engine outcomes (never trusting stored summary booleans alone),
and verifies every claimed metric in README.md, CONFORMANCE.md, render_showcase.py, and
(optionally) reply_draft.md.

Usage:
  python3 benchmarks/verify_numbers.py [--reply-draft PATH] [--self-test]
"""
import argparse
import copy
import json
import math
import re
import statistics
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
RECEIPTS = REPO / "benchmarks/receipts"


def load_receipts():
    s1 = json.loads((RECEIPTS / "stage1_conformance.json").read_text())
    s2 = json.loads((RECEIPTS / "stage2_ci_and_redteam.json").read_text())
    s3 = json.loads((RECEIPTS / "stage3_benchmark.json").read_text())
    return s1, s2, s3


def parse_suite_json_from_tail(tail_lines, label):
    for line in reversed(tail_lines):
        line = line.strip()
        if line.startswith("{") and line.endswith("}"):
            return json.loads(line)
    raise ValueError(f"Could not parse JSON summary from {label} tail: {tail_lines!r}")


def verify_sample_stats(samples_ms, stored, expected_n, ctx, errors):
    if not isinstance(samples_ms, list) or len(samples_ms) != expected_n:
        errors.append(f"{ctx}: expected {expected_n} raw samples_ms, got {len(samples_ms) if isinstance(samples_ms, list) else type(samples_ms).__name__}")
        return None
    s = sorted(samples_ms)
    med = round(statistics.median(s), 2)
    mean = round(statistics.mean(s), 2)
    mn = round(s[0], 2)
    mx = round(s[-1], 2)
    p25 = round(s[len(s) // 4], 2)
    p75 = round(s[(3 * len(s)) // 4], 2)
    iqr = round(p75 - p25, 2)
    for k, calc in (
        ("median_ms", med),
        ("mean_ms", mean),
        ("min_ms", mn),
        ("max_ms", mx),
        ("p25_ms", p25),
        ("p75_ms", p75),
        ("iqr_ms", iqr),
    ):
        if k in stored and abs(stored[k] - calc) > 0.02:
            errors.append(f"{ctx}.{k}: stored={stored[k]} != recomputed={calc} from raw samples_ms={samples_ms}")
    return med


def recompute_and_verify_stage3(s3, errors):
    runs = s3["toolchain"]["runs_per_cell"]
    models = s3["models"]
    arms = ("tlc", "everystate", "fasttlc_bp0", "fasttlc")
    recomputed_models = {}

    for mname, mdata in models.items():
        recomputed_models[mname] = {}
        for w in ("1", "auto"):
            wdata = mdata["workers"][w]
            meds = {}
            for arm in arms:
                adata = wdata[arm]
                med = verify_sample_stats(adata.get("samples_ms"), adata, runs, f"models.{mname}.w={w}.{arm}", errors)
                meds[arm] = med if med is not None else adata["median_ms"]
            vs_tlc = round(meds["tlc"] / meds["fasttlc"], 2)
            vs_es = round(meds["everystate"] / meds["fasttlc"], 2)
            bp0_vs_es = round(meds["everystate"] / meds["fasttlc_bp0"], 2)
            for k, calc in (
                ("speedup_fasttlc_vs_tlc", vs_tlc),
                ("speedup_fasttlc_vs_everystate", vs_es),
                ("speedup_bp0_vs_everystate", bp0_vs_es),
            ):
                if abs(wdata[k] - calc) > 0.02:
                    errors.append(f"models.{mname}.w={w}.{k}: stored={wdata[k]} != recomputed={calc}")
            recomputed_models[mname][w] = {
                "meds": meds,
                "vs_tlc": vs_tlc,
                "vs_es": vs_es,
                "bp0_vs_es": bp0_vs_es,
                "rss": {a: wdata[a]["peak_rss_mb"] for a in arms},
            }

    # Recompute 7-model aggregates directly from raw-recomputed medians
    recomputed_agg = {}
    for w in ("1", "auto"):
        agg = s3["aggregates"][w]
        totals = {a: round(sum(recomputed_models[m][w]["meds"][a] for m in models), 2) for a in arms}
        peak_rss = {a: round(max(recomputed_models[m][w]["rss"][a] for m in models), 2) for a in arms}
        for a in arms:
            if abs(agg["total_median_ms"][a] - totals[a]) > 0.05:
                errors.append(f"aggregates.w={w}.total_median_ms.{a}: stored={agg['total_median_ms'][a]} != recomputed={totals[a]}")
            if abs(agg["max_peak_rss_mb"][a] - peak_rss[a]) > 0.02:
                errors.append(f"aggregates.w={w}.max_peak_rss_mb.{a}: stored={agg['max_peak_rss_mb'][a]} != recomputed={peak_rss[a]}")
        tot_vs_tlc = round(totals["tlc"] / totals["fasttlc"], 2)
        tot_vs_es = round(totals["everystate"] / totals["fasttlc"], 2)
        tot_bp0_es = round(totals["everystate"] / totals["fasttlc_bp0"], 2)
        ram_vs_tlc = round(peak_rss["tlc"] / peak_rss["fasttlc"], 2)
        ram_vs_es = round(peak_rss["everystate"] / peak_rss["fasttlc"], 2)
        geo_vs_tlc_raw = round(math.exp(statistics.mean(math.log(recomputed_models[m][w]["meds"]["tlc"] / recomputed_models[m][w]["meds"]["fasttlc"]) for m in models)), 2)
        geo_vs_es_raw = round(math.exp(statistics.mean(math.log(recomputed_models[m][w]["meds"]["everystate"] / recomputed_models[m][w]["meds"]["fasttlc"]) for m in models)), 2)
        geo_bp0_es_raw = round(math.exp(statistics.mean(math.log(recomputed_models[m][w]["meds"]["everystate"] / recomputed_models[m][w]["meds"]["fasttlc_bp0"]) for m in models)), 2)
        geo_vs_tlc_stored_formula = round(math.exp(statistics.mean(math.log(recomputed_models[m][w]["vs_tlc"]) for m in models)), 2)
        geo_vs_es_stored_formula = round(math.exp(statistics.mean(math.log(recomputed_models[m][w]["vs_es"]) for m in models)), 2)
        geo_bp0_es_stored_formula = round(math.exp(statistics.mean(math.log(recomputed_models[m][w]["bp0_vs_es"]) for m in models)), 2)
        for k, calc in (
            ("total_speedup_fasttlc_vs_tlc", tot_vs_tlc),
            ("total_speedup_fasttlc_vs_everystate", tot_vs_es),
            ("total_speedup_bp0_vs_everystate", tot_bp0_es),
            ("ram_reduction_vs_tlc", ram_vs_tlc),
            ("ram_reduction_vs_everystate", ram_vs_es),
            ("geomean_speedup_fasttlc_vs_tlc", geo_vs_tlc_stored_formula),
            ("geomean_speedup_fasttlc_vs_everystate", geo_vs_es_stored_formula),
            ("geomean_speedup_bp0_vs_everystate", geo_bp0_es_stored_formula),
        ):
            if abs(agg[k] - calc) > 0.02:
                errors.append(f"aggregates.w={w}.{k}: stored={agg[k]} != recomputed={calc}")
        if (
            abs(geo_vs_tlc_raw - geo_vs_tlc_stored_formula) > 0.05
            or abs(geo_vs_es_raw - geo_vs_es_stored_formula) > 0.05
            or abs(geo_bp0_es_raw - geo_bp0_es_stored_formula) > 0.05
        ):
            errors.append(f"aggregates.w={w}: unrounded geomean diverged unexpectedly from stored geomean")
        recomputed_agg[w] = {
            "totals": totals,
            "peak_rss": peak_rss,
            "tot_vs_tlc": tot_vs_tlc,
            "tot_vs_es": tot_vs_es,
            "geo_vs_tlc": geo_vs_tlc_stored_formula,
            "geo_vs_es": geo_vs_es_stored_formula,
            "geo_vs_es_raw": geo_vs_es_raw,
            "ram_vs_tlc": ram_vs_tlc,
        }

    # Recompute 3-layer CI pipeline directly from raw samples_ms
    recomputed_ci = {}
    for w in ("1", "auto"):
        cdata = s3["ci_pipeline_3layer"][w]
        cmeds = {}
        crss = {}
        clayers = {}
        for arm in ("tlc", "everystate", "fasttlc"):
            tot_block = cdata[arm]["total"]
            med = verify_sample_stats(tot_block.get("samples_ms"), tot_block, runs, f"ci_pipeline_3layer.w={w}.{arm}", errors)
            cmeds[arm] = med if med is not None else tot_block["median_ms"]
            crss[arm] = tot_block["peak_rss_mb"]
            clayers[arm] = (
                cdata[arm]["layer1_median_ms"],
                cdata[arm]["layer2_median_ms"],
                cdata[arm]["layer3_median_ms"],
            )
        vs_tlc = round(cmeds["tlc"] / cmeds["fasttlc"], 2)
        vs_es = round(cmeds["everystate"] / cmeds["fasttlc"], 2)
        if abs(cdata["speedup_fasttlc_vs_tlc"] - vs_tlc) > 0.02:
            errors.append(f"ci_pipeline_3layer.w={w}.speedup_fasttlc_vs_tlc: stored={cdata['speedup_fasttlc_vs_tlc']} != recomputed={vs_tlc}")
        if abs(cdata["speedup_fasttlc_vs_everystate"] - vs_es) > 0.02:
            errors.append(f"ci_pipeline_3layer.w={w}.speedup_fasttlc_vs_everystate: stored={cdata['speedup_fasttlc_vs_everystate']} != recomputed={vs_es}")
        recomputed_ci[w] = {"meds": cmeds, "rss": crss, "layers": clayers, "vs_tlc": vs_tlc, "vs_es": vs_es}

    return recomputed_models, recomputed_agg, recomputed_ci


def verify_stage2_raw(s2, errors):
    # Layer 1: raw tlc vs fasttlc_w1/auto/bp0 must all be ok, exit=0, exact counts, exact depth on w1/bp0
    l1_pass = 0
    for row in s2["layer1_exhaustive"]:
        t, f1, fa, fb = row["tlc"], row["fasttlc_w1"], row["fasttlc_auto"], row["fasttlc_bp0"]
        ok = (
            t["kind"] == f1["kind"] == fa["kind"] == fb["kind"] == "ok"
            and t["exit"] == f1["exit"] == fa["exit"] == fb["exit"] == 0
            and t["generated"] == f1["generated"] == fa["generated"] == fb["generated"]
            and t["distinct"] == f1["distinct"] == fa["distinct"] == fb["distinct"]
            and t["depth"] == f1["depth"] == fb["depth"]
            and row["verdict_w1"] == row["verdict_auto"] == row["verdict_bp0"] == "PASS"
        )
        if ok:
            l1_pass += 1
        else:
            errors.append(f"Stage 2 Layer 1 raw parity mismatch on {row['name']}: tlc={t} ft1={f1} fta={fa} ftb={fb}")

    # Layer 2: raw tlc vs fasttlc must all fail (non-zero exit), match kind & exit across all modes, exact counts at w1/bp0, and exact trace_len for non-liveness
    l2_pass = 0
    l2_safety_trace_exact = 0
    l2_safety_total = 0
    for row in s2["layer2_negative_faults"]:
        t, f1, fa, fb = row["tlc"], row["fasttlc_w1"], row["fasttlc_auto"], row["fasttlc_bp0"]
        ok = (
            t["kind"] != "ok"
            and t["exit"] != 0
            and t["kind"] == f1["kind"] == fa["kind"] == fb["kind"]
            and t["exit"] == f1["exit"] == fa["exit"] == fb["exit"]
            and t["generated"] == f1["generated"] == fb["generated"]
            and t["distinct"] == f1["distinct"] == fb["distinct"]
            and row["verdict_w1"] == row["verdict_auto"] == row["verdict_bp0"] == "PASS"
        )
        if t["kind"] != "liveness":
            l2_safety_total += 1
            if t["trace_len"] == f1["trace_len"] == fb["trace_len"]:
                l2_safety_trace_exact += 1
            else:
                ok = False
        if ok:
            l2_pass += 1
        else:
            errors.append(f"Stage 2 Layer 2 raw parity mismatch on {row['name']}: tlc={t} ft1={f1} fta={fa} ftb={fb}")

    # Layer 3: raw conforms & fail_line must agree between expected, tlc, and fasttlc
    l3_pass = 0
    for row in s2["layer3_trace_checking"]:
        ok = (
            row["expected_conform"] == row["tlc_conforms"] == row["fasttlc_conforms"]
            and row["expected_fail_line"] == row["tlc_fail_line"] == row["fasttlc_fail_line"]
            and row["exact_1to1_match"] is True
        )
        if row["expected_conform"]:
            ok = ok and row["tlc_exit"] == 0 and row["fasttlc_exit"] == 0
        else:
            ok = ok and row["tlc_exit"] == 10 and row["fasttlc_exit"] == 20
        if ok:
            l3_pass += 1
        else:
            errors.append(f"Stage 2 Layer 3 raw trace mismatch on {row['name']}: {row}")

    # Red-team 24: verify verdict class across all modes, fasttlc_auto counts on ok specs, exact runtime-error exits (75 vs 255), and exact exit/count/trace tallies
    red_class_pass = 0
    red_exact_exit_cnt = 0
    red_exact_trace = 0
    red_runtime_err_75_255 = 0
    for row in s2["adversarial_redteam_24"]:
        t, f1, fa, fb = row["tlc"], row["fasttlc_w1"], row["fasttlc_auto"], row["fasttlc_bp0"]
        class_ok = (
            t["kind"] == f1["kind"] == fa["kind"] == fb["kind"]
            and row["verdict_w1"] == row["verdict_auto"] == row["verdict_bp0"] == row.get("verdict_bp_vs_bp0", "PASS") == "PASS"
        )
        if t["kind"] == "ok":
            class_ok = class_ok and (
                t["generated"] == fa["generated"] and t["distinct"] == fa["distinct"]
            )
        if t["kind"] == "error":
            if t["exit"] == 75 and f1["exit"] == fa["exit"] == fb["exit"] == 255:
                red_runtime_err_75_255 += 1
            else:
                class_ok = False
        if class_ok:
            red_class_pass += 1
        else:
            errors.append(f"Stage 2 red-team raw mismatch on {row['name']}: tlc={t} ft1={f1} fta={fa} ftb={fb}")
        same_ex_cnt = (
            t["exit"] == f1["exit"] == fa["exit"] == fb["exit"]
            and t["generated"] == f1["generated"] == fb["generated"]
            and t["distinct"] == f1["distinct"] == fb["distinct"]
        )
        if same_ex_cnt:
            red_exact_exit_cnt += 1
            if t["trace_len"] == f1["trace_len"] == fb["trace_len"]:
                red_exact_trace += 1

    return {
        "l1_pass": l1_pass,
        "l1_total": len(s2["layer1_exhaustive"]),
        "l2_pass": l2_pass,
        "l2_total": len(s2["layer2_negative_faults"]),
        "l2_safety_trace_exact": l2_safety_trace_exact,
        "l2_safety_total": l2_safety_total,
        "l3_pass": l3_pass,
        "l3_total": len(s2["layer3_trace_checking"]),
        "red_class_pass": red_class_pass,
        "red_total": len(s2["adversarial_redteam_24"]),
        "red_exact_exit_cnt": red_exact_exit_cnt,
        "red_exact_trace": red_exact_trace,
        "red_runtime_err_75_255": red_runtime_err_75_255,
    }


def check_all(s1, s2, s3, reply_draft_path=None):
    errors = []

    # 1. Recompute all Stage 3 numbers from raw arrays
    rec_models, rec_agg, rec_ci = recompute_and_verify_stage3(s3, errors)

    # 2. Verify Stage 2 raw verdicts directly
    s2v = verify_stage2_raw(s2, errors)

    # 3. Verify Stage 1 internal consistency + dynamic builtin parsing (zero hardcoded +33/+22)
    ex = s1["tlaplus_examples_le30s"]
    tm = s1["tlc_test_model"]
    if sum(ex["tally_w1"].values()) != ex["total_cases"]:
        errors.append(f"Stage 1 Examples tally_w1 sum != total_cases ({ex['tally_w1']} vs {ex['total_cases']})")
    if sum(tm["tally_w1"].values()) != tm["total_cases"]:
        errors.append(f"Stage 1 test-model tally_w1 sum != total_cases ({tm['tally_w1']} vs {tm['total_cases']})")

    sc_json = parse_suite_json_from_tail(s1["builtin_suites"]["statechart"]["tail"], "statechart")
    cm_json = parse_suite_json_from_tail(s1["builtin_suites"]["community"]["tail"], "community")
    if sc_json.get("fail", 1) != 0 or cm_json.get("fail", 1) != 0:
        errors.append(f"Builtin suite failure detected: statechart={sc_json}, community={cm_json}")
    rust_pass = s1["builtin_suites"]["rust_unit_tests"]["pass"]
    node_pass = s1["builtin_suites"]["node_tests_total_pass"]
    if s1["builtin_suites"]["rust_unit_tests"].get("fail", 0) != 0 or s1["builtin_suites"].get("node_tests_total_fail", 0) != 0:
        errors.append("Rust or Node builtin test failure recorded in Stage 1 receipt")
    builtin_pass = rust_pass + node_pass + sc_json["pass"] + cm_json["pass"]

    ex_det_pass = ex["tally_w1"]["PASS"]
    ex_det_total = ex["total_cases"] - ex["tally_w1"].get("COUNT", 0)
    ex_5s_det_pass = ex["le_5s_tally_w1"]["PASS"]
    ex_5s_det_total = ex["le_5s_total"] - ex["le_5s_tally_w1"].get("COUNT", 0)
    tm_pass = tm["tally_w1"]["PASS"]
    tm_skip = tm["tally_w1"].get("SKIP", 0)
    tm_checked = tm["total_cases"] - tm_skip
    tm_known_diffs = tm_checked - tm_pass
    if len(tm["non_pass_w1"]) != tm_known_diffs:
        errors.append(f"Stage 1 len(non_pass_w1)={len(tm['non_pass_w1'])} != tm_known_diffs={tm_known_diffs}")

    ex_bp_checked = ex["total_cases"] - ex["tally_bp_vs_bp0"].get("SKIP", 0)
    ex_bp_pass = ex["tally_bp_vs_bp0"]["PASS"]
    tm_bp_checked = tm["total_cases"] - tm["tally_bp_vs_bp0"].get("SKIP", 0)
    tm_bp_pass = tm["tally_bp_vs_bp0"]["PASS"]
    bp_total_pass = ex_bp_pass + tm_bp_pass
    bp_total_checked = ex_bp_checked + tm_bp_checked

    adv_pass = s1["adversarial_16"]["tally_w1"]["PASS"] + s2v["red_class_pass"]
    adv_total = s1["adversarial_16"]["total_cases"] + s2v["red_total"]

    if ex_det_pass != ex_det_total:
        errors.append(f"Examples deterministic parity failed: {ex_det_pass}/{ex_det_total}")
    if bp_total_pass != bp_total_checked:
        errors.append(f"Bitpack vs BP0 parity incomplete: {bp_total_pass}/{bp_total_checked}")
    if adv_pass != adv_total:
        errors.append(f"Adversarial parity incomplete: {adv_pass}/{adv_total}")
    if not s1["strict_sany_check"]["parity_with_tlc"]:
        errors.append("strict-sany live check did not pass")

    # 4. Verify all claimed numbers in README.md and CONFORMANCE.md
    readme = (REPO / "README.md").read_text()
    conformance = (REPO / "CONFORMANCE.md").read_text()
    sha_prefix = s3["toolchain"]["tla2tools_sha256"][:12]

    lf_rss_auto = rec_models["LeaseFence"]["auto"]["rss"]["fasttlc"]
    cm_rss_auto = rec_models["Commit"]["auto"]["rss"]["fasttlc"]
    ci_w1_ram_red = rec_ci["1"]["rss"]["tlc"] / rec_ci["1"]["rss"]["fasttlc"]
    ci_auto_ram_red = rec_ci["auto"]["rss"]["tlc"] / rec_ci["auto"]["rss"]["fasttlc"]
    bp_ram_red = rec_agg["auto"]["peak_rss"]["tlc"] / cm_rss_auto
    fmt_layers = lambda tup: f"{tup[0]:,.0f} / {tup[1]:,.0f} / {tup[2]:,.0f}"

    readme_tokens = [
        f"{ex_det_pass} / {ex_det_total}",
        f"{ex_5s_det_pass} / {ex_5s_det_total}",
        f"{tm_pass} / {tm_checked}",
        f"{bp_total_pass} / {bp_total_checked}",
        f"{s2v['l1_pass']} / {s2v['l1_total']}",
        f"{s2v['l2_pass']} / {s2v['l2_total']}",
        f"{s2v['l3_pass']} / {s2v['l3_total']}",
        f"{adv_pass} / {adv_total}",
        f"{s2v['red_exact_exit_cnt']} / {s2v['red_total']}",
        f"{s2v['red_exact_trace']} / {s2v['red_total']}",
        f"{builtin_pass} / {builtin_pass}",
        f"blockedPass: {cm_json['blockedPass']}, blockedFail: {cm_json['blockedFail']}",
        sha_prefix,
        "RandomElementXandY.cfg",
        f"{rec_ci['1']['meds']['tlc']:,.1f} ms",
        f"{rec_ci['1']['meds']['everystate']:,.1f} ms",
        f"{rec_ci['1']['meds']['fasttlc']:,.1f} ms",
        f"{rec_ci['1']['vs_tlc']:.2f}x",
        f"{rec_ci['1']['vs_es']:.2f}x",
        fmt_layers(rec_ci["1"]["layers"]["tlc"]),
        fmt_layers(rec_ci["1"]["layers"]["fasttlc"]),
        f"{ci_w1_ram_red:.1f}x",
        f"{rec_ci['auto']['meds']['tlc']:,.1f} ms",
        f"{rec_ci['auto']['meds']['everystate']:,.1f} ms",
        f"{rec_ci['auto']['meds']['fasttlc']:,.1f} ms",
        f"{rec_ci['auto']['vs_tlc']:.2f}x",
        f"{rec_ci['auto']['vs_es']:.2f}x",
        fmt_layers(rec_ci["auto"]["layers"]["tlc"]),
        fmt_layers(rec_ci["auto"]["layers"]["fasttlc"]),
        f"{ci_auto_ram_red:.1f}x",
        f"{lf_rss_auto:.1f} MiB",
        f"{cm_rss_auto:.2f} MiB",
        f"{bp_ram_red:.1f}x",
        f"{rec_models['LeaseFence']['auto']['meds']['fasttlc']:.1f} ms",
        f"{rec_models['LeaseFence']['auto']['vs_tlc']:.2f}x",
        f"{rec_models['LeaseFence']['auto']['vs_es']:.2f}x",
        f"{rec_models['BillingProjection']['auto']['meds']['fasttlc']:.1f} ms",
        f"{rec_models['Commit']['auto']['meds']['fasttlc']:.1f} ms",
        f"{rec_models['Philosophers']['auto']['meds']['fasttlc']:.1f} ms",
        f"{rec_models['GameOfLife']['auto']['meds']['fasttlc']:.1f} ms",
        f"{rec_models['Pipeline36']['auto']['meds']['fasttlc']:.1f} ms",
        f"{rec_models['Queue']['auto']['meds']['fasttlc']:.1f} ms",
        f"{rec_agg['1']['totals']['tlc']:,.1f} / {rec_agg['auto']['totals']['tlc']:,.1f} ms",
        f"{rec_agg['1']['totals']['everystate']:,.1f} / {rec_agg['auto']['totals']['everystate']:,.1f} ms",
        f"{rec_agg['1']['totals']['fasttlc']:,.1f} / {rec_agg['auto']['totals']['fasttlc']:,.1f} ms",
        f"{rec_agg['1']['tot_vs_tlc']:.2f}x / {rec_agg['auto']['tot_vs_tlc']:.2f}x",
        f"{rec_agg['1']['tot_vs_es']:.2f}x / {rec_agg['auto']['tot_vs_es']:.2f}x",
        f"{rec_agg['1']['geo_vs_tlc']:.2f}x / {rec_agg['auto']['geo_vs_tlc']:.2f}x",
        f"{rec_agg['1']['geo_vs_es']:.2f}x / {rec_agg['auto']['geo_vs_es']:.2f}x",
        f"{rec_agg['1']['geo_vs_es_raw']:.2f}x / {rec_agg['auto']['geo_vs_es_raw']:.2f}x",
        f"{rec_agg['1']['peak_rss']['tlc']:,.1f} / {rec_agg['auto']['peak_rss']['tlc']:,.1f} MiB",
        f"{rec_agg['1']['peak_rss']['fasttlc']:,.1f} / {rec_agg['auto']['peak_rss']['fasttlc']:,.1f} MiB",
        f"{rec_agg['1']['ram_vs_tlc']:.2f}x / {rec_agg['auto']['ram_vs_tlc']:.2f}x",
    ]
    for mname, mdata in s3["models"].items():
        ora = mdata["oracle"]
        readme_tokens.append(f"{ora['generated']:,} / {ora['distinct']:,} / {ora['depth']}")
    for tok in readme_tokens:
        if tok not in readme:
            errors.append(f"README.md missing receipt-backed token: {tok!r}")

    conf_tokens = [
        f"{ex_det_pass} / {ex_det_total}",
        f"{ex_5s_det_pass} / {ex_5s_det_total}",
        f"{tm_pass} / {tm_checked}",
        f"{tm_bp_pass} / {tm_bp_checked}",
        f"{ex_bp_pass} / {ex_bp_checked}",
        f"{s2v['l1_pass']} / {s2v['l1_total']}",
        f"{s2v['l2_pass']} / {s2v['l2_total']}",
        f"{s2v['l3_pass']} / {s2v['l3_total']}",
        f"{adv_pass} / {adv_total}",
        f"{s2v['red_exact_exit_cnt']} / {s2v['red_total']}",
        f"{s2v['red_exact_trace']} / {s2v['red_total']}",
        f"{builtin_pass} / {builtin_pass}",
        "Github648.cfg",
        sha_prefix,
    ]
    for tok in conf_tokens:
        if tok not in conformance:
            errors.append(f"CONFORMANCE.md missing receipt-backed token: {tok!r}")

    # Every single one of the 19 non_pass_w1 filenames MUST be explicitly disclosed in CONFORMANCE.md
    for item in tm["non_pass_w1"]:
        if item["key"] not in conformance:
            errors.append(f"CONFORMANCE.md missing non_pass_w1 filename: {item['key']!r}")

    # 5. Optional reply_draft.md verification
    if reply_draft_path is not None and Path(reply_draft_path).exists():
        reply = Path(reply_draft_path).read_text()
        reply_tokens = [
            f"{ex_det_pass} / {ex_det_total}",
            f"{tm_pass} / {tm_checked}",
            f"{bp_total_pass} / {bp_total_checked}",
            f"{s2v['l2_pass']} / {s2v['l2_total']}",
            f"{s2v['l3_pass']} / {s2v['l3_total']}",
            f"{adv_pass} / {adv_total}",
            f"{s2v['red_exact_exit_cnt']} / {s2v['red_total']}",
            "RandomElementXandY",
            f"{rec_ci['auto']['meds']['tlc']/1000:.2f} s",
            f"{round(rec_ci['auto']['meds']['everystate'])} ms",
            f"{round(rec_ci['auto']['meds']['fasttlc'])} ms",
            f"{rec_ci['auto']['vs_tlc']:.1f}x",
            f"{rec_ci['auto']['vs_es']:.2f}x",
            f"{rec_models['LeaseFence']['auto']['meds']['fasttlc']:.1f} ms",
            f"{rec_agg['auto']['tot_vs_tlc']:.1f}x",
            f"{rec_agg['auto']['geo_vs_tlc']:.1f}x",
        ]
        for tok in reply_tokens:
            if tok not in reply:
                errors.append(f"reply_draft.md missing receipt-backed token: {tok!r}")
        if "\u2014" in reply:
            errors.append("reply_draft.md contains an em dash (\\u2014)")

    # 6. Prose, path, and dynamic-rendering hygiene checks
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

    render_src = (REPO / "benchmarks/render_showcase.py").read_text()
    if "stage1_conformance.json" not in render_src or "stage3_benchmark.json" not in render_src:
        errors.append("render_showcase.py must load receipts dynamically")
    for hard in ("18855", "20499", "30432", "17901", "1016432"):
        if hard in render_src:
            errors.append(f"render_showcase.py contains hardcoded receipt value {hard}")

    return errors


def run_self_test(s1, s2, s3, reply_draft_path=None):
    errs = check_all(s1, s2, s3, reply_draft_path=reply_draft_path)
    if errs:
        print("SELF-TEST FAIL (baseline check failed):", file=sys.stderr)
        for e in errs:
            print(f"  - {e}", file=sys.stderr)
        return 1

    # Negative-control 1: tamper raw LeaseFence samples_ms WITHOUT altering stored summary
    s3_raw_mut = copy.deepcopy(s3)
    s3_raw_mut["models"]["LeaseFence"]["workers"]["auto"]["fasttlc"]["samples_ms"] = [10000.0] * 5
    e_raw = check_all(s1, s2, s3_raw_mut, reply_draft_path=reply_draft_path)
    if not e_raw:
        print("SELF-TEST FAIL: raw samples_ms mutation was NOT detected!", file=sys.stderr)
        return 1

    # Negative-control 2: tamper raw Stage 2 Layer-2 fasttlc outcome WITHOUT altering verdict_w1
    s2_raw_mut = copy.deepcopy(s2)
    s2_raw_mut["layer2_negative_faults"][0]["fasttlc_w1"]["exit"] = 0
    s2_raw_mut["layer2_negative_faults"][0]["fasttlc_w1"]["kind"] = "ok"
    e_s2 = check_all(s1, s2_raw_mut, s3, reply_draft_path=reply_draft_path)
    if not e_s2:
        print("SELF-TEST FAIL: raw Stage 2 Layer-2 mutation was NOT detected!", file=sys.stderr)
        return 1

    # Negative-control 3: tamper CI pipeline summary
    s3_ci_mut = copy.deepcopy(s3)
    s3_ci_mut["ci_pipeline_3layer"]["auto"]["fasttlc"]["total"]["median_ms"] += 50.0
    s3_ci_mut["ci_pipeline_3layer"]["auto"]["speedup_fasttlc_vs_tlc"] = 12.34
    e_ci = check_all(s1, s2, s3_ci_mut, reply_draft_path=reply_draft_path)
    if not e_ci:
        print("SELF-TEST FAIL: CI summary drift mutation was NOT detected!", file=sys.stderr)
        return 1

    # Negative-control 4: tamper Stage 1 conformance count
    s1_mut = copy.deepcopy(s1)
    s1_mut["tlaplus_examples_le30s"]["tally_w1"]["PASS"] -= 1
    e_s1 = check_all(s1_mut, s2, s3, reply_draft_path=reply_draft_path)
    if not e_s1:
        print("SELF-TEST FAIL: Stage 1 conformance mutation was NOT detected!", file=sys.stderr)
        return 1

    print(
        "PASS: All raw-array recomputations, raw verdict checks, and doc tokens verified (0 errors); "
        f"4 negative-control mutations caught (raw_samples={len(e_raw)}, raw_stage2={len(e_s2)}, ci_drift={len(e_ci)}, stage1_drift={len(e_s1)})."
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
    print("PASS: All raw-array recomputations, raw verdict checks, and doc tokens verified (0 errors).")


if __name__ == "__main__":
    main()
