#!/usr/bin/env python3
"""DR006-A2.2: Gram outer-product attachments for next four bank-tail overlap modes per sector.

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
        "99": "c6a0a5f389662df49a513c063cf94d8e9ace558b83311d4d785305645e50da31",
        "101": "6b62d54aa326ec28ee2bf6dbdae517e4ecb1a877640bcf0e8aab64e3cb6c7be2",
        "103": "31d26216c2a8203f484b02d9040039cf3e5203f85cf4c4776cd57209b98553cd",
        "105": "1dd73f14277319b845e55c5212ce3fc222a982ebd9de9e0a2078c67a95da4313"
    },
    "2": {
        "98": "0ba623698d5b81efcdb802634640f4748f976fbdfa31c13832bbd83035cf2e08",
        "100": "19f60bdfa70533f966483cbff619ee277d60b7188e78c0ef9056fef46af6ac1e",
        "102": "df0797890ccc1b37d45117b0572437064bebf65d1faa88bd9fd1a420fcb2789e",
        "104": "098c5ce6f54a4c945658a9fdeaba7b9b78edf78499ef2ab513dc151660c16a41"
    }
}


def generate_one(source: Path, weights: Path, responses: Path, out: Path, j: int):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(6, 10)] and bank[(j-(2*n+s))//2] == j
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
    for k in range(6, 10):
        generate_one(source, weights, responses, out, start+2*k)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "weights", "responses", "out"):
        ap.add_argument(arg, type=Path)
    a = ap.parse_args()
    generate(a.source, a.weights, a.responses, a.out)
