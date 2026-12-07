#!/usr/bin/env python3
"""DR006-A2.2: Gram outer-product attachments for four pending bank-tail overlap modes per sector.

Generated Lean is a candidate until native compilation and axiom audit.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS

WEIGHT = {
    "1": "a449d4333772ed20a8f9205924682e01f24467987ad158b4ef86543d7b3ce43a",
    "2": "57d3416b7e3a95efede450f60460a588f59a18205f8f6ff14a17ce519a1f1993",
}
RESPONSE = {
    "1": {
        "91": "7579e540401e28be803c0d4c2b91319c4500bba63c435ac045ebe97221b0d2ab",
        "93": "84ad57d0318e0978715175ac0e4f87b001546b5460f74321871532726e99f001",
        "95": "2c077b0d7c471bc3bba15a6721117573b1f14d5799e00a0b66c6709ea7bf03f1",
        "97": "ee6e7698b5d9aaeac13910264774ec36ae041175b4a6530fbd227517de081c5b"
    },
    "2": {
        "90": "bff80e0b1e5f185a863ec9daae386391d1d6f59654ff4760c489816be91a2917",
        "92": "16e572aa3e7b0ae3e1dceda4f513240c23272b1c46ec5b335b585751cc2f42fa",
        "94": "e9205b9d2df528d2390a7d73ee6d45511965a86670a367adf75da7070b1b1076",
        "96": "eb020d80bbb8d85efa6909ec862d9018c903c68d6579eaf569a5075b0d2fdb8f"
    }
}


def generate_one(source: Path, weights: Path, responses: Path, out: Path, j: int):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(2, 6)] and bank[(j-(2*n+s))//2] == j
    p, frame = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    wmod = f"{p}TailBatchOverlap000"
    w, r = f"{wmod}Weight{j}", f"{p}TailOverlapResponse{j}"
    assert sha(weights / f"{wmod}.lean") == WEIGHT[sector]
    assert sha(responses / f"{r}.lean") == RESPONSE[sector][str(j)]
    name = f"{p}TailOverlapGram{j}"
    lines = [
        f"import {wmod}", f"import {r}", "import SumSound",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Rows CRALP.Reduce CRALP.Checks",
        f"noncomputable def {name}Real (k : ℕ) : ℝ :=",
        f"  if h : k < {frame}.n then zent {frame} {r}Q {p}triallamReal {j} ⟨k, h⟩ else 0",
        f"theorem {name}Vector : VEncl {frame}.n {r}Z {name}Real := by",
        "  constructor",
        f"  · unfold {r}Z",
        "    rw [zRow_map]",
        "    simp",
        "  · intro k hk",
        f"    simpa [{name}Real, dif_pos hk] using {r}Sound ⟨k, hk⟩",
        f"def {name} : List (List Box) := gramBox {frame}.n [({w}, {r}Z)]",
        f"theorem {name}Sound : MEncl {frame}.n {frame}.n {name}",
        f"    (fun i k => 0 + ((wt {j})⁻¹ * {name}Real i) * {name}Real k) := by",
        f"  have h := menc_addOuter (menc_zmat {frame}.n {frame}.n)",
        f"    (venc_smul {w}Sound {name}Vector) {name}Vector",
        f"  simpa [{name}, gramBox, sumOuter, addOuter_eq] using h",
        "end CRALP.Driver",
        f"#print axioms CRALP.Driver.{name}Vector",
        f"#print axioms CRALP.Driver.{name}Sound",
    ]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{name}.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(lines) + "\n")
    print(json.dumps(dict(sector=sector, frequency=j, input_sha256=digest,
        weight_sha256=WEIGHT[sector], response_sha256=RESPONSE[sector][str(j)],
        source_sha256=sha(dest), gram_modes=1, CR_ALP_admitted=False,
        status="SOURCE_ONLY"), sort_keys=True))


def generate(source: Path, weights: Path, responses: Path, out: Path):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    start = 2*len(low)+int(sector)
    assert bank == list(range(start, 851, 2))
    for k in range(2, 6):
        generate_one(source, weights, responses, out, start+2*k)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "weights", "responses", "out"):
        ap.add_argument(arg, type=Path)
    a = ap.parse_args()
    generate(a.source, a.weights, a.responses, a.out)
