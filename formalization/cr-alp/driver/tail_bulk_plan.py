"""Read-only scheduling from audited mode inventories. Never certify receipts here."""
import hashlib
import json
from pathlib import Path

# Canonical bytes from the original 16-mode plan, authenticated by run 47565142751.
DIGEST = {
    1: "2984e83a318f761cb86907235590af0fa4e69289507e3019b06075cd3ade9dff",
    2: "5c3ec1273bf8c91000e00ddbeca81dc4e0aae9f35800ffece136b6321e36c4cf",
}


def frozen_plan(s, root):
    """Reconstitute the plan for receipt-only jobs. Require exact original SHA-256."""
    record = json.loads((root / "DR006A22-weight-batches-run-47565142751" /
                         "receipts.json").read_bytes())
    rows = [r for r in record["batches"] if r["sector"] == s]
    if (record["run_id"] != 47565142751 or record["conclusion"] != "success"
            or record["CR_ALP_admitted"] is not False or len(rows) != 2
            or {r["kind"] for r in rows} != {"overlap", "off_bank"}
            or {r["plan_sha256"] for r in rows} != {DIGEST[s]}):
        raise ValueError("weight custody mismatch")
    n, count = 44-s, 980+s
    groups = {"overlap": list(range(88-s, 851, 2)),
              "off_bank": list(range(850+s, 2049, 2))}
    obligations = ["inverse_weight", "response_row", "trial_residual"]
    batches, pilots = [], []
    for kind, modes in groups.items():
        pilots.append(dict(id=f"S{s}-pilot-{kind}", kind=kind, modes=modes[:1],
                           obligations=obligations, status="RECEIPTS_TO_CHECK"))
        for i, start in enumerate(range(1, len(modes), 16)):
            batches.append(dict(id=f"S{s}-{kind}-{i:03d}", kind=kind,
                                modes=modes[start:start+16], obligations=obligations))
    plan = dict(stage="DR006-A2.2 full-tail coverage plan", sector=str(s),
                input_sha256=rows[0]["input_sha256"], chunk_size=16, limit_exclusive=2049,
                low_count=n, bank_count=381+s, tail_count=count, overlap_count=381+s,
                off_bank_count=599, pilot_modes={k: m[0] for k, m in groups.items()},
                pilot_batches=pilots, remaining_count=count-2,
                response_coefficients_required=count*n, residual_coefficients_required=count,
                inverse_weights_required=count, batches=batches, CR_ALP_admitted=False,
                status="PLAN_ONLY")
    for row in rows:
        if (row["input_sha256"] != plan["input_sha256"] or
                row["modes"] != groups[row["kind"]][1:17]):
            raise ValueError("weight batch differs from plan")
    canonical(plan)
    return plan


def canonical(plan):
    data = (json.dumps(plan, indent=2, sort_keys=True) + "\n").encode()
    if hashlib.sha256(data).hexdigest() != DIGEST[int(plan["sector"])]:
        raise ValueError("frozen plan mismatch")
    return data


def pending(plan, verified):
    """After compatibility, reject any partial chunk, duplicate or foreign mode."""
    canonical(plan)
    done = set(verified)
    target = set(range(88-int(plan["sector"]), 2049, 2))
    required = set(plan["pilot_modes"].values()) | set(plan["batches"][0]["modes"])
    if (len(done) != len(verified) or any(type(j) is not int for j in verified)
            or not required <= done <= target):
        raise ValueError("invalid inventory or compatibility incomplete")
    todo = []
    for batch in plan["batches"]:
        modes = set(batch["modes"])
        if modes.isdisjoint(done):
            todo.append(batch)
        elif not modes <= done:
            raise ValueError("partial chunk " + batch["id"])
    if set(j for b in todo for j in b["modes"]) != target - done:
        raise ValueError("coverage partition mismatch")
    return todo


if __name__ == "__main__":
    import sys
    root, output = map(Path, sys.argv[1:])
    for sector in (1, 2):
        with (output / f"tail-plan{sector}.json").open("xb") as stream:
            stream.write(canonical(frozen_plan(sector, root)))
