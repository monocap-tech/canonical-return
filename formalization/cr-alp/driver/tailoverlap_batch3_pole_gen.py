#!/usr/bin/env python3
"""DR006-A2.2: original pole responses for third four bank-tail overlap modes per sector.

Generated source requires native compilation and axiom audit.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS

OVERLAP_LOW = {
    "1": {
        "107": "27d87827193d3127f61a3422c4560c6d25f0f52f6f685fb3217790131fd97705",
        "109": "5d965f05c9e0b28a0e8fc395ef2c88441ed00b26758ddca5bea02df051cd6230",
        "111": "8bb026af6744012268cace7389203e174c8191f1916ed59b06651c49837ad295",
        "113": "05d5f30cae218270579bae7185ba6c65b5f2811bfb7e95b9c94aeffa5604530f"
    },
    "2": {
        "106": "27d209f6172e245163df549ed19dbc9626935bba2ecc0ad5322f13bda945a510",
        "108": "edcfe8bd54a12453d8a727db5f79c6392c52264d8f66ed1184131f6b6489ab62",
        "110": "8177131977ac030c0bb358a76644dffd19265ea17e82b2d896b6f32e3cb64f15",
        "112": "f4d49b81422698c26d9f069f13c5c6c74f22837ba2787724864294d63fde3b90"
    }
}


def generate_one(source, overlaplow, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert j not in low and bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(10, 14)] and bank[(j-(2*n+s))//2] == j
    p, e = f"S{s}", "true" if s == 1 else "false"
    F = "evenFrame" if s == 1 else "oddFrame"
    t = f"{p}TailOverlapLow{j}"
    assert sha(overlaplow / f"{t}.lean") == OVERLAP_LOW[sector][str(j)]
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
        overlaplow_sha256=OVERLAP_LOW[sector][str(j)], source_sha256=sha(dest),
        response_coefficients=0, residual_coefficients=0,
        CR_ALP_admitted=False, status="SOURCE_ONLY"), sort_keys=True))


def generate(source, overlaplow, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    start = 2*len(low)+int(sector)
    assert bank == list(range(start, 851, 2))
    for k in range(10, 14):
        generate_one(source, overlaplow, out, start+2*k)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "overlaplow", "out"):
        parser.add_argument(name, type=Path)
    a = parser.parse_args()
    generate(a.source, a.overlaplow, a.out)
