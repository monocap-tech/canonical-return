#!/usr/bin/env python3
"""Generate the first 16 pending inverse-weight enclosures in each tail partition.

Source-only until native Lean compilation, exact declaration and axiom audit.
"""
import argparse
import json
from pathlib import Path

from polerow_gen import sha, PINS

KINDS = {"overlap": "Overlap", "off_bank": "OffBank"}


def generate(plan_path: Path, kind: str, out: Path):
    plan = json.loads(plan_path.read_text())
    s = int(plan["sector"])
    assert s in (1, 2) and kind in KINDS
    assert plan["input_sha256"] == PINS[str(s)]
    assert plan["chunk_size"] == 16 and plan["status"] == "PLAN_ONLY"
    assert plan["CR_ALP_admitted"] is False
    batches = [b for b in plan["batches"] if b["kind"] == kind]
    assert batches and batches[0]["id"] == f"S{s}-{kind}-000"
    modes = batches[0]["modes"]
    start = (2*plan["low_count"]+s+2) if kind == "overlap" else (852+s)
    assert modes == list(range(start, start+32, 2))
    assert batches[0]["obligations"] == ["inverse_weight", "response_row", "trial_residual"]
    module = f"S{s}TailBatch{KINDS[kind]}000"
    lines = ["import SumSound", "set_option maxRecDepth 200000",
             "set_option maxHeartbeats 0", "namespace CRALP.Driver"]
    names = []
    for j in modes:
        name = f"{module}Weight{j}"
        names.extend([name+"Ok", name+"Sound"])
        lines += [
            f"def {name} : CRALP.Pilot.Box := CRALP.Rows.iwBox (CRALP.Freq.dcapQ {j})",
            f"theorem {name}Ok : CRALP.Rows.iwOk (CRALP.Freq.dcapQ {j}) = true := by",
            "  decide +kernel",
            f"theorem {name}Sound : CRALP.Pilot.Encl {name} (CRALP.Reduce.wt {j})⁻¹ := by",
            f"  exact CRALP.Rows.wt_enc {j} {name}Ok",
        ]
    lines.append("end CRALP.Driver")
    lines += [f"#print axioms CRALP.Driver.{name}" for name in names]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{module}.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(lines)+"\n")
    print(json.dumps({"stage": "DR006-A2.2 first pending weight batch",
        "sector": s, "kind": kind, "batch_id": batches[0]["id"],
        "modes": modes, "input_sha256": plan["input_sha256"],
        "plan_sha256": sha(plan_path), "source_sha256": sha(dest),
        "inverse_weights": len(modes), "response_coefficients": 0,
        "residual_coefficients": 0, "CR_ALP_admitted": False,
        "status": "SOURCE_ONLY"}, sort_keys=True))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("plan", type=Path)
    ap.add_argument("kind", choices=KINDS)
    ap.add_argument("out", type=Path)
    args = ap.parse_args()
    generate(args.plan, args.kind, args.out)
