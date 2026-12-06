#!/usr/bin/env python3
"""Generate deterministic valid and tampered JSONL traces for LeaseFence Layer-3 trace checking."""
import copy
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent
TRACES = BASE / "traces"
TRACES.mkdir(parents=True, exist_ok=True)


def init_state():
    return {
        "owner": "none",
        "leaseEpoch": 0,
        "leasePhase": "idle",
        "wakePending": False,
        "stopEpoch": 0,
        "workerToken": {"w1": 0, "w2": 0, "w3": 0},
        "workerState": {"w1": "idle", "w2": "idle", "w3": "idle"},
        "dbEpoch": 0,
        "prevDbEpoch": 0,
        "lastWriteLeaseEpoch": 0,
        "dbOwner": "none",
        "dbWrites": 0,
        "badRelease": False,
    }


def step_acquire(s, w):
    n = copy.deepcopy(s)
    n["owner"] = w
    n["leaseEpoch"] += 1
    n["leasePhase"] = "active"
    n["workerToken"][w] = n["leaseEpoch"]
    n["workerState"][w] = "running"
    n["wakePending"] = False
    return n


def step_prepare_write(s, w):
    n = copy.deepcopy(s)
    n["workerState"][w] = "writing"
    return n


def step_commit_write(s, w):
    n = copy.deepcopy(s)
    n["prevDbEpoch"] = n["dbEpoch"]
    n["dbEpoch"] = n["workerToken"][w]
    n["lastWriteLeaseEpoch"] = n["leaseEpoch"]
    n["dbOwner"] = w
    n["dbWrites"] += 1
    n["workerState"][w] = "running"
    return n


def step_stall(s, w):
    n = copy.deepcopy(s)
    n["workerState"][w] = "paused"
    return n


def step_resume(s, w):
    n = copy.deepcopy(s)
    n["workerState"][w] = "writing"
    return n


def step_expire(s):
    n = copy.deepcopy(s)
    n["leasePhase"] = "idle"
    n["owner"] = "none"
    return n


def step_request_wake_stop(s):
    n = copy.deepcopy(s)
    n["wakePending"] = True
    n["leasePhase"] = "stopping"
    n["stopEpoch"] = n["leaseEpoch"]
    return n


def step_complete_wake_stop(s, w):
    n = copy.deepcopy(s)
    n["leasePhase"] = "idle"
    n["owner"] = "none"
    n["wakePending"] = False
    n["workerState"][w] = "idle"
    return n


def step_reject_stale(s, w):
    n = copy.deepcopy(s)
    n["workerState"][w] = "idle"
    n["workerToken"][w] = 0
    return n


def step_release(s, w):
    n = copy.deepcopy(s)
    n["owner"] = "none"
    n["leasePhase"] = "idle"
    n["workerState"][w] = "idle"
    return n


def write_trace(name, records, expected_conform, expected_fail_line=None, description=""):
    p = TRACES / f"{name}.jsonl"
    with open(p, "w") as f:
        for r in records:
            f.write(json.dumps(r, separators=(",", ":")) + "\n")
    cfg = TRACES / f"{name}.tlc.cfg"
    cfg.write_text(
        f"""INIT TraceInit
NEXT TraceNext
CONSTANTS
  Workers = {{"w1", "w2", "w3"}}
  NoWorker = "none"
  MaxEpoch = 4
  MaxWrites = 2
  CheckWriteFence = TRUE
  CheckWakeStopFence = TRUE
  AllowStaleEpoch = FALSE
  DropReleaseGuard = FALSE
  AllowDeadlock = FALSE
  AllowTypeOverflow = FALSE
  TraceFile = "traces/{name}.jsonl"
INVARIANTS
  TypeOK
  NoSplitBrainWrite
  WakeStopConsistency
  MonotonicDbEpoch
  ReleaseOnlyByOwner
POSTCONDITION
  TraceAccepted
"""
    )
    return {
        "name": name,
        "jsonl": f"traces/{name}.jsonl",
        "tlc_cfg": f"traces/{name}.tlc.cfg",
        "length": len(records),
        "expected_conform": expected_conform,
        "expected_fail_line": expected_fail_line,
        "description": description,
    }


def main():
    manifest = []

    # 1. Valid normal multi-worker turn handoff + wake-stop + commits (12 lines)
    s0 = init_state()
    s1 = step_acquire(s0, "w1")
    s2 = step_prepare_write(s1, "w1")
    s3 = step_commit_write(s2, "w1")
    s4 = step_request_wake_stop(s3)
    s5 = step_complete_wake_stop(s4, "w1")
    s6 = step_acquire(s5, "w2")
    s7 = step_prepare_write(s6, "w2")
    s8 = step_commit_write(s7, "w2")
    s9 = step_release(s8, "w2")
    s10 = step_acquire(s9, "w3")
    s11 = step_release(s10, "w3")
    manifest.append(
        write_trace(
            "valid_normal_handoff",
            [{"state": st} for st in [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]],
            True,
            None,
            "12-step full-state valid turn lease handoff across w1 -> w2 -> w3 with wake-stop fence and 2 DB commits.",
        )
    )

    # 2. Valid failover where stalled w1 resumes and is fenced off cleanly (11 lines)
    f0 = init_state()
    f1 = step_acquire(f0, "w1")
    f2 = step_prepare_write(f1, "w1")
    f3 = step_stall(f2, "w1")
    f4 = step_expire(f3)
    f5 = step_acquire(f4, "w2")
    f6 = step_resume(f5, "w1")
    f7 = step_reject_stale(f6, "w1")
    f8 = step_prepare_write(f7, "w2")
    f9 = step_commit_write(f8, "w2")
    f10 = step_release(f9, "w2")
    manifest.append(
        write_trace(
            "valid_stale_worker_fenced",
            [{"state": st} for st in [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10]],
            True,
            None,
            "11-step valid failover where GC-stalled w1 resumes after expiry and DB rejects its stale token.",
        )
    )

    # 3. Valid partial DB-row observations (only DB + lease columns logged, worker internals omitted!)
    partial_keys = ("owner", "leaseEpoch", "leasePhase", "dbEpoch", "dbOwner", "dbWrites")
    partial_seq = [{"state": {k: st[k] for k in partial_keys}} for st in [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]]
    manifest.append(
        write_trace(
            "valid_partial_db_rows",
            partial_seq,
            True,
            None,
            "10-step partial observation trace containing only Postgres row columns (workerToken/workerState omitted).",
        )
    )

    # 4. Tampered: split-brain stale write committed by w1 at line 8 after w2 holds epoch 2
    bad_split = copy.deepcopy([f0, f1, f2, f3, f4, f5, f6])
    illegal_commit = copy.deepcopy(f6)
    illegal_commit["dbEpoch"] = 1
    illegal_commit["dbOwner"] = "w1"
    illegal_commit["dbWrites"] = 1
    illegal_commit["workerState"]["w1"] = "running"
    bad_split.append(illegal_commit)
    manifest.append(
        write_trace(
            "tampered_split_brain_write",
            [{"state": st} for st in bad_split],
            False,
            8,
            "Tampered trace: stalled worker w1 bypasses fencing token and commits row at line 8 while w2 holds epoch 2.",
        )
    )

    # 5. Tampered: monotonic epoch regression at line 6
    bad_epoch = copy.deepcopy([s0, s1, s2, s3, s4])
    regressed = copy.deepcopy(s5)
    regressed["dbEpoch"] = 0
    bad_epoch.append(regressed)
    manifest.append(
        write_trace(
            "tampered_epoch_rollback",
            [{"state": st} for st in bad_epoch],
            False,
            6,
            "Tampered trace: database fencing epoch regresses from 1 to 0 at line 6.",
        )
    )

    # 6. Tampered: non-owner w2 hijacks w1's active lease without expiry/release (epoch jumps 1 -> 2 while active)
    bad_rel = copy.deepcopy([s0, s1])
    steal_rel = copy.deepcopy(s1)
    steal_rel["owner"] = "w2"
    steal_rel["leaseEpoch"] = 2
    steal_rel["workerToken"]["w2"] = 2
    steal_rel["workerState"]["w2"] = "running"
    bad_rel.append(steal_rel)
    manifest.append(
        write_trace(
            "tampered_lease_hijack",
            [{"state": st} for st in bad_rel],
            False,
            3,
            "Tampered trace: worker w2 hijacks active lease directly from w1 at line 3 without release or expiry.",
        )
    )

    # 7. Tampered: phantom write skipping Acquire & PrepareWrite at line 2
    phantom = copy.deepcopy(s0)
    phantom["dbEpoch"] = 1
    phantom["dbOwner"] = "w1"
    phantom["dbWrites"] = 1
    manifest.append(
        write_trace(
            "tampered_phantom_write",
            [{"state": s0}, {"state": phantom}],
            False,
            2,
            "Tampered trace: database row mutates at line 2 without any worker acquiring the lease.",
        )
    )

    # 8. Tampered: illegal initial state at line 1 (non-zero epoch on clean boot)
    bad_boot = init_state()
    bad_boot["leaseEpoch"] = 2
    manifest.append(
        write_trace(
            "tampered_bad_init",
            [{"state": bad_boot}, {"state": s1}],
            False,
            1,
            "Tampered trace: initial row state at line 1 violates Init (leaseEpoch = 2 instead of 0).",
        )
    )

    (TRACES / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Generated {len(manifest)} traces in {TRACES}")


if __name__ == "__main__":
    main()
