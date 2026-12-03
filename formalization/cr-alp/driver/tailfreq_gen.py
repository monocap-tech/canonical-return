#!/usr/bin/env python3
"""DR006-A2.2: original frequency/diagonal/pole boxes at the off-bank pilot modes.

The generated Lean module must pass its Boolean check in the kernel before any
analytic Boxes or entry soundness declaration is accepted. No response or
residual coefficient is claimed here.
"""
import argparse
import json
import sys
from pathlib import Path

from driver_gen import box, load
from polerow_gen import sha, PINS

TRIAL = {
    "1": "c9600bedf9870c3e7a31a3dc1f0d9164fe077874837b310bb80d1a040d66522c",
    "2": "cf98e33aace7533f7412eeb3d9d95585eef98e6c988f3676cf749ca8ce998172",
}
REPLICA = {
    "freq_replica.py": "8688e58b77ad0cde1c944e375a651090817acbe72755c366b45937bed1216f1b",
    "diag_replica.py": "6c5ebb8adb08bf22a4605784062d1ad16875653ebe16647682ef757d7cfbce22",
    "pole_replica.py": "4c4cc339a1e7ef831b6d6069d5f26083483a67fa20e3685754c09579d867c7dd",
    "Comparator.lean": "959d1a5fa19deceb8267ce6b4a16dafbfd7d2905ed52245726c4b9861ea5aed0",
}


def generate(source: Path, trial: Path, out: Path) -> None:
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s = int(sector)
    j = 850 + s
    assert low == list(range(s, 2 * len(low) + s, 2))
    assert bank == list(range(2 * len(low) + s, 851, 2))
    assert j not in low and j not in bank and j < 2049
    assert sha(trial / f"S{s}Trial.lean") == TRIAL[sector]
    parent = Path(__file__).resolve().parent.parent
    freq = parent / "freq"
    for file, expected in REPLICA.items():
        actual = freq / file if file.endswith(".py") else parent / file
        assert sha(actual) == expected, (file, sha(actual))
    sys.path.insert(0, str(freq))
    import pole_replica as replica
    even = s == 1
    v, a, t, good_freq = replica.freq(even, j)
    bd, cd, good_diag = replica.diag(even, j)
    bp, cp, good_pole = replica.pole(even, j)
    assert good_freq and good_diag and good_pole
    e = "true" if even else "false"
    name = f"S{s}TailFreq{j}"
    vals = [box(x) for x in (bd, cd, bp, cp)]
    L = [
        f"import S{s}Trial", "import FreqAllSound",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Assemble",
        f"def {name} : Freq := ⟨{box(v)}, {box(a)}, {box(t)}⟩",
    ]
    for label, value in zip(("bd", "cd", "bp", "cp"), vals):
        L.append(f"def {name}_{label} : Box := {value}")
    L += [
        f"theorem {name}Check : allCheck {e} {j} {name}.v {name}.a {name}.t "
        + " ".join(f"{name}_{x}" for x in ("bd", "cd", "bp", "cp")) + " = true := by",
        "  decide +kernel",
        f"theorem {name}Boxes : Boxes {e} {j} {name} :=",
        f"  (all_sound {e} {j} (by norm_num) _ _ _ _ _ _ _ {name}Check).1",
        f"theorem {name}Entries :",
        f"    Encl {name}_bd (bE {e} (some {j}) (some {j}))",
        f"    ∧ Encl {name}_cd (cE {e} (some {j}) (some {j}))",
        f"    ∧ Encl {name}_bp (bE {e} (some {j}) none)",
        f"    ∧ Encl {name}_cp (cE {e} (some {j}) none) :=",
        f"  (all_sound {e} {j} (by norm_num) _ _ _ _ _ _ _ {name}Check).2",
        "end CRALP.Driver",
    ]
    L += [f"#print axioms CRALP.Driver.{name}{key}"
          for key in ("Check", "Boxes", "Entries")]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{name}.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps({"stage": "DR006-A2.2", "sector": sector, "frequency": j,
        "input_sha256": digest, "trial_sha256": TRIAL[sector],
        "source_sha256": sha(dest), "replica_sha256": REPLICA,
        "declarations": [name + key for key in ("Check", "Boxes", "Entries")],
        "response_coefficients": 0, "residual_coefficients": 0,
        "CR_ALP_admitted": False, "status": "SOURCE_ONLY"}, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "trial", "out"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    generate(args.source, args.trial, args.out)
