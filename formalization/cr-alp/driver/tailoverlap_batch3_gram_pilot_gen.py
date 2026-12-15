#!/usr/bin/env python3
"""DR006-A2.2: Gram outer-product attachments for third four bank-tail overlap modes per sector.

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
        "107": "f9e241b55f66a49228a0b6cbde4fb04f8a3e2a4d4e65a63681a4a53433981d58",
        "109": "d0d4ac293abc29275ad9454cbd20e28f9fde948df6372cb35234fa229233d8e8",
        "111": "b09cb53c84f4414486c65f575a5f5f9088207a2e5308d03d8eba2fe87f235486",
        "113": "2faf87f3df1a55846a3e2f097a9908437d24deb0169f28089efcbb0af9133525"
    },
    "2": {
        "106": "754071e411749a56e44f12322e9fbdb0e3f1ccdd0cb0f1a152dfd2948e3317bf",
        "108": "fbcce18d76cfa881acb8da718e32a97e40cce221ca1c53d18fed452fadc53b13",
        "110": "b9e988edea01bd4cdd469c2cb690053106d4f1a84cddd142d7bdcd1922adf7f1",
        "112": "ac4ebf7adfc040c1d0367e4184147a575e742d822fc504a951c02dd1bf863105"
    }
}


def generate_one(source: Path, weights: Path, responses: Path, out: Path, j: int):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(10, 14)] and bank[(j-(2*n+s))//2] == j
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
    for k in range(10, 14):
        generate_one(source, weights, responses, out, start+2*k)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "weights", "responses", "out"):
        ap.add_argument(arg, type=Path)
    a = ap.parse_args()
    generate(a.source, a.weights, a.responses, a.out)
