#!/usr/bin/env python3
"""DR006-A2.2: original response rows for next four bank-tail overlap modes per sector.

Emitted soundness declarations are candidates until native Lean and axiom audit.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS, TYPED, LOW

TRIAL = {
    "1": "c9600bedf9870c3e7a31a3dc1f0d9164fe077874837b310bb80d1a040d66522c",
    "2": "cf98e33aace7533f7412eeb3d9d95585eef98e6c988f3676cf749ca8ce998172",
}
TAILLOW = {
    "1": {
        "99": "cf2cb597f14d88db5ddaddd7b79c505883e66746560cf2b89e3ef9e2aa9bfac6",
        "101": "4c5193f0687412c75dd75e4cfafe26614593ede70b456e48100cf805f563e441",
        "103": "158cac9065273e122e025cd648d237589e5a1f5db85d975af24de4f5821c5e4a",
        "105": "80b0f7da643f16e23b4f0bf0387d4828a2d38a4c01c2fb318899fed811141fae"
    },
    "2": {
        "98": "81e8e59f5f53718a160e7a0256584b45e84c4a6ab0629599336f019f46901d00",
        "100": "e3b4620f6f454d5b31f1ddf7235618d0d9a90f62e245b1b6ed5fd767243673b3",
        "102": "e095f7759bcbb18bc85aaf382ce449cfcc3307a26d64b944aaec68708aa98431",
        "104": "9c849eb3d8cb0d0fc21edc7e35f286f993b495178ea58344338763c10b6695c4"
    }
}
TAILPOLE = {
    "1": {
        "99": "8b4be556f8807815a7cb5eb782e3ec65192881292dccbb85b9f6f380d68bd01f",
        "101": "d2818c8fc2778769d7591bc522c82e739a1c0609436d12a9ff3d725b4e854e08",
        "103": "c53ff6ee0ff51379a20c3cc241a821b2ed1ad5c3a2aabf7bd2c81fa3ac7707fe",
        "105": "e6537a15b4952065f6b4796d6d880408a2c2dcec65a82055ba7d2c3da34c700d"
    },
    "2": {
        "98": "6eacd7343ae04237afd28afc0b92c59163ea159ccdac1ab9ff53f6dce11c30a5",
        "100": "1e77346f90e73ea893a568381ccefed9e0436d27c29dd92e97e216eb2d10ed70",
        "102": "bee32ba9ced06d8fbd95d7765732f43bf9df62364242d4df1d4026aae3ad3742",
        "104": "06e52c5160e42e1e79e078e373d31ce215b220ddf09204e953dcf7fdaeabe615"
    }
}
TAILCORR = {
    "1": {
        "99": "5aefa5e0e036dbbab577c4591f4b1a5529a838f1f50058893d9025a95fa2e9b5",
        "101": "841601b9d92a48434f0502b1c94ba336081ccbd69d430cf650ae7867f6d89b21",
        "103": "4785287e62b5d5169dfdb4550ec7a1998d87bc2e6769ba73b6703a303ad6bf03",
        "105": "0b143efdfed399d19246f193ea9e3931c2015a11a5f9f7e081406f55dd8873a9"
    },
    "2": {
        "98": "17c1b366e50d3cc85d363cea2ec58cefbd0e8c946a4e1614557865282550690f",
        "100": "2cdcc5ed34b04b4ad9fc9bb13a04d07ea4dfcbe3c34abfae540e5aa21d3675b1",
        "102": "460faa18374e6b2209477c4b2d00a915d582f99291d1a03edc3a693607b5d15e",
        "104": "e1e17b35e56aa37122191fc0929f6a771583bd25f62614a7c4fa3130052f559d"
    }
}


def generate_one(source, typed, lowphysical, trial, taillow, tailpole, tailcorr, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(6, 10)] and bank[(j-(2*n+s))//2] == j
    p, F = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    e, side = "true" if s == 1 else "false", "even" if s == 1 else "odd"
    pins = [(typed, f"{p}Typed.lean", TYPED[sector]),
            (lowphysical, f"{p}LowPhysical.lean", LOW[sector]),
            (trial, f"{p}Trial.lean", TRIAL[sector]),
            (taillow, f"{p}TailOverlapLow{j}.lean", TAILLOW[sector][str(j)]),
            (tailpole, f"{p}TailOverlapPole{j}.lean", TAILPOLE[sector][str(j)]),
            (tailcorr, f"{p}TailOverlapCorr{j}.lean", TAILCORR[sector][str(j)])]
    for root, name, expected in pins:
        assert sha(root / name) == expected, (name, sha(root / name))
    name = f"{p}TailOverlapResponse{j}"
    L = [
        f"import {p}Trial", f"import {p}TailOverlapLow{j}",
        f"import {p}TailOverlapPole{j}", f"import {p}TailOverlapCorr{j}",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Block CRALP.Assemble CRALP.Represent CRALP.Checks",
        f"noncomputable def {name}Q : Matrix (Fin {F}.N) (Fin {F}.n) ℝ :=",
        f"  fun b i => (({p}typedY b).getD i.val 0 : ℝ) / gS",
        f"theorem {name}Qcol (i : Fin {F}.n) :",
        f"    colQ {F} {name}Q i = yv {p}typedY i.val := rfl",
        f"theorem {name}Tail : Tl {F} {j} := by",
        "  refine ⟨by norm_num, ?_, ?_⟩",
        f"  · change -((-1 : ℝ) ^ {j}) = ({1 if s == 1 else -1} : ℝ)",
        "    norm_num",
        "  · intro i",
        "    have hi := i.isLt",
        f"    change (i : ℕ) < {n} at hi",
        f"    change {j} ≠ 2 * (i : ℕ) + {s}",
        "    omega",
        f"theorem {name}BmPos : 0 < (bmB {e}).lo := by decide +kernel",
        f"def {name}Pv (i : Fin {F}.n) : Box := gneg (gdiv (lowMom {F} i) (bmB {e}))",
        f"theorem {name}PvSound (i : Fin {F}.n) : Encl ({name}Pv i) (pv {F} i) := by",
        f"  exact encl_neg (encl_divP (lowMom_sound {F} {side}LowOk i)",
        f"    (CRALP.Freq.encl_bm {e}) {name}BmPos)",
        f"def {name}CorrAt (i : Fin {F}.n) : Box :=",
        f"  ({p}TailOverlapCorr{j}C).getD i.val ⟨0, 0⟩",
        f"theorem {name}CorrSound (i : Fin {F}.n) : Encl ({name}CorrAt i)",
        f"    (rowv {F} (cE {e}) (colQ {F} {name}Q i) (some {j})) := by",
        f"  rw [{name}Qcol]",
        f"  exact {p}TailOverlapCorr{j}Sound.2 i.val i.isLt",
        f"def {name}Z : List Box := zRow {p}TailOverlapPole{j}Response {p}TailOverlapPole{j}Cm",
        f"  ((List.finRange {F}.n).map fun i => ({p}TailOverlapLow{j}Pair i).1)",
        f"  ((List.finRange {F}.n).map {name}Pv)",
        f"  ((List.finRange {F}.n).map {name}CorrAt)",
        f"  ((List.finRange {F}.n).map fun i => {p}triallamBox.getD i.val ⟨0, 0⟩)",
        f"theorem {name}Sound (i : Fin {F}.n) : Encl ({name}Z.getD i.val ⟨0, 0⟩)",
        f"    (zent {F} {name}Q {p}triallamReal {j} i) := by",
        f"  exact zRow_sound {F} {name}Q {p}triallamReal {j} {name}Tail",
        f"    (fun i => ({p}TailOverlapLow{j}Pair i).1) {name}Pv {name}CorrAt",
        f"    (fun i => {p}triallamBox.getD i.val ⟨0, 0⟩)",
        f"    (fun i => ({p}TailOverlapLow{j}Sound i).2) {name}PvSound {name}CorrSound",
        f"    {p}triallamSound {p}TailOverlapPole{j}ResponseSound {p}TailOverlapPole{j}CmSound i",
        "end CRALP.Driver",
    ]
    L += [f"#print axioms CRALP.Driver.{name}{suffix}"
          for suffix in ("Qcol", "Tail", "BmPos", "PvSound", "CorrSound", "Sound")]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{name}.lean"
    if dest.exists(): raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps(dict(sector=sector, frequency=j, input_sha256=digest,
        typed_sha256=TYPED[sector], lowphysical_sha256=LOW[sector],
        trial_sha256=TRIAL[sector], taillow_sha256=TAILLOW[sector][str(j)],
        tailpole_sha256=TAILPOLE[sector][str(j)], tailcorr_sha256=TAILCORR[sector][str(j)],
        source_sha256=sha(dest), response_coefficients=n, residual_coefficients=0,
        CR_ALP_admitted=False, status="SOURCE_ONLY"), sort_keys=True))


def generate(source, typed, lowphysical, trial, taillow, tailpole, tailcorr, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    start = 2*len(low)+int(sector)
    assert bank == list(range(start, 851, 2))
    for k in range(6, 10):
        generate_one(source, typed, lowphysical, trial, taillow, tailpole, tailcorr, out, start+2*k)


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "typed", "lowphysical", "trial", "taillow", "tailpole", "tailcorr", "out"):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    generate(a.source,a.typed,a.lowphysical,a.trial,a.taillow,a.tailpole,a.tailcorr,a.out)
