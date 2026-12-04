#!/usr/bin/env python3
"""DR006-A2.2: certify the first two overlapping bank-tail inverse weights.

This certifies the inverse weights at the first overlapping tail frequencies.
It does not certify the complete weighted tail accumulation.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS

TRIAL = {
    "1": "c9600bedf9870c3e7a31a3dc1f0d9164fe077874837b310bb80d1a040d66522c",
    "2": "cf98e33aace7533f7412eeb3d9d95585eef98e6c988f3676cf749ca8ce998172",
}


def generate(source: Path, trial: Path, out: Path) -> None:
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s = int(sector)
    j = 2 * len(low) + s
    assert low == list(range(s, 2 * len(low) + s, 2))
    assert bank == list(range(2 * len(low) + s, 851, 2))
    assert j not in low and j == bank[0] and j < 2049
    trial_file = trial / f"S{s}Trial.lean"
    assert sha(trial_file) == TRIAL[sector]
    name = f"S{s}TailOverlapWeight{j}"
    body = [
        f"import S{s}Trial",
        "import SumSound",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        f"def {name} : CRALP.Pilot.Box := CRALP.Rows.iwBox (CRALP.Freq.dcapQ {j})",
        f"theorem {name}Ok : CRALP.Rows.iwOk (CRALP.Freq.dcapQ {j}) = true := by",
        "  decide +kernel",
        f"theorem {name}Sound : CRALP.Pilot.Encl {name} (CRALP.Reduce.wt {j})⁻¹ := by",
        f"  exact CRALP.Rows.wt_enc {j} {name}Ok",
        "end CRALP.Driver",
        f"#print axioms CRALP.Driver.{name}Ok",
        f"#print axioms CRALP.Driver.{name}Sound",
    ]
    out.mkdir(parents=True, exist_ok=True)
    target = out / f"{name}.lean"
    if target.exists():
        raise FileExistsError(target)
    target.write_text("\n".join(body) + "\n")
    print(json.dumps({"stage": "DR006-A2.2", "sector": sector, "frequency": j,
        "input_sha256": digest, "trial_sha256": TRIAL[sector],
        "source_sha256": sha(target), "declarations": [name + "Ok", name + "Sound"],
        "response_coefficients": 0, "residual_coefficients": 0,
        "inverse_weights": 1, "CR_ALP_admitted": False,
        "status": "SOURCE_ONLY"}, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "trial", "out"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    generate(args.source, args.trial, args.out)
