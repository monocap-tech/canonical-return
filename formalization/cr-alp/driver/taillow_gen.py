#!/usr/bin/env python3
"""DR006-A2.2: check all off-bank low-to-tail pairs and their original entry enclosures.

No bank contraction, response coefficient, or residual coefficient is certified.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS, LOW

FREQ = {
    "1": "b7dc98216439294f97e5450d7f9af51a60cbb1d739dc600bad667474479bdbf6",
    "2": "83eab88a123f39ef78ec8b6bc557e2bbf25e1e3a364d428850023bb598d1b52b",
}


def generate(source: Path, lowphysical: Path, tailfreq: Path, out: Path) -> None:
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    j = 850 + s
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j not in low and j not in bank
    p = f"S{s}"
    assert sha(lowphysical / f"{p}LowPhysical.lean") == LOW[sector]
    assert sha(tailfreq / f"{p}TailFreq{j}.lean") == FREQ[sector]
    F = "evenFrame" if s == 1 else "oddFrame"
    e = "true" if s == 1 else "false"
    t = f"{p}TailFreq{j}"
    name = f"{p}TailLow{j}"
    L = [
        f"import {p}LowPhysical",
        f"import {t}",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Block CRALP.Assemble",
        f"def {name}Pair (i : Fin {F}.n) : Box × Box × Bool :=",
        f"  lowOne (10^12) {t} ({p}lowFreq i) false {t}_bd {t}_cd",
        f"theorem {name}Ok (i : Fin {F}.n) : ({name}Pair i).2.2 = true := by",
        "  fin_cases i <;> decide +kernel",
        f"theorem {name}Sound (i : Fin {F}.n) :",
        f"    Encl ({name}Pair i).2.1 (cE {e} (some ({F}.idx i)) (some {j}))",
        f"    ∧ Encl ({name}Pair i).1 (rxl {F} {j} i) := by",
        f"  have hij : {F}.idx i ≠ {j} := by",
        "    have hi := i.isLt",
        f"    change (i : ℕ) < {n} at hi",
        f"    change 2 * (i : ℕ) + {s} ≠ {j}",
        "    omega",
        f"  have run : {name}Pair i = (({name}Pair i).1, ({name}Pair i).2.1, true) :=",
        f"    Prod.ext rfl (Prod.ext rfl ({name}Ok i))",
        f"  have h := lowOne_sound {e} ({F}.idx i) {j} {t}Boxes ({p}lowFreq_sound i)",
        f"    (by simp [hij]) {t}Entries.1 {t}Entries.2.1 run",
        f"  change Encl ({name}Pair i).2.1 (cE {e} (some ({F}.idx i)) (some {j}))",
        f"    ∧ Encl ({name}Pair i).1 (CRALP.Block.rx {e} ({F}.idx i) {j})",
        "  exact ⟨h.1, h.2.2 hij⟩",
        "end CRALP.Driver",
        f"#print axioms CRALP.Driver.{name}Ok",
        f"#print axioms CRALP.Driver.{name}Sound",
    ]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{name}.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps({"stage": "DR006-A2.2", "sector": sector, "frequency": j,
        "input_sha256": digest, "lowphysical_sha256": LOW[sector],
        "tailfreq_sha256": FREQ[sector], "source_sha256": sha(dest),
        "low_pairs": n, "response_coefficients": 0, "residual_coefficients": 0,
        "CR_ALP_admitted": False, "status": "SOURCE_ONLY"}, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "lowphysical", "tailfreq", "out"):
        parser.add_argument(arg, type=Path)
    a = parser.parse_args()
    generate(a.source, a.lowphysical, a.tailfreq, a.out)
