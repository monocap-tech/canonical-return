#!/usr/bin/env python3
"""DR006-A2.2: original pole response at second bank-tail overlap 89/88.

Generated source requires native compilation and axiom audit.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS

OVERLAP_LOW = {
    "1": "842cbe1993b5a3706648c1c0547d695e1422c4f254f405b7a512a958e16cf6ae",
    "2": "ca5118868131d2277c9dbd3acc8411e54b1fc845cad3c3aa8a081f107f16210a",
}


def generate(source, overlaplow, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    j = 2*n+s+2
    assert j not in low and bank[1] == j and j < 2049
    p, e = f"S{s}", "true" if s == 1 else "false"
    F = "evenFrame" if s == 1 else "oddFrame"
    t = f"{p}TailOverlapLow{j}"
    assert sha(overlaplow / f"{t}.lean") == OVERLAP_LOW[sector]
    name = f"{p}TailOverlapPole{j}"
    L = [
        f"import {t}", "import RowSound",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows",
        f"def {name}Cm : Box := cmBox {e} {p}v{j}.v",
        f"theorem {name}CmOk : cmOk {p}v{j}.v = true := by decide +kernel",
        f"theorem {name}CmSound : Encl {name}Cm (CRALP.GammaEntries.cm {e} {j}) :=",
        f"  cm_sound {e} {j} {t}Boxes.1 {name}CmOk",
        f"def {name}Response : Box := prowBox {e} (bmB {e}) {name}Cm {t}Bp",
        f"theorem {name}ResponseSound : Encl {name}Response (prow {F} {j}) :=",
        f"  prow_sound {F} {j} (CRALP.Freq.encl_bm {e}) {name}CmSound {t}Entries.2.2.1",
        "end CRALP.Driver",
    ]
    L += [f"#print axioms CRALP.Driver.{name}{suffix}"
          for suffix in ("CmOk", "CmSound", "ResponseSound")]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{name}.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps(dict(sector=sector, frequency=j, input_sha256=digest,
        overlaplow_sha256=OVERLAP_LOW[sector], source_sha256=sha(dest),
        response_coefficients=0, residual_coefficients=0,
        CR_ALP_admitted=False, status="SOURCE_ONLY"), sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "overlaplow", "out"):
        parser.add_argument(name, type=Path)
    a = parser.parse_args()
    generate(a.source, a.overlaplow, a.out)
