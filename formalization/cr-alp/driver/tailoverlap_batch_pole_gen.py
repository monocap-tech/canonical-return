#!/usr/bin/env python3
"""DR006-A2.2: original pole responses for four pending bank-tail overlap modes per sector.

Generated source requires native compilation and axiom audit.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS

OVERLAP_LOW = {
    "1": {
        "91": "d221a4e41bf2bb2333175cc4b70b6054452ece08c44e0cac355eff1fd54c10b7",
        "93": "808840950765c88d6a3b6a5000f894c1f4b0428279667494767b9e87a2d68c0d",
        "95": "e841229ac46ebac632be19fc4826e3443d656be9e301d177c2b855f9c97039e3",
        "97": "9ffdb5b89692791916873f28ae6e0a92bee9c96368999ca8b068cf8eb569285e"
    },
    "2": {
        "90": "c392d38141992f31d43022da3f28a59709bf190a21416615ff0c5497142b8c0b",
        "92": "a69a8cc27c46d3ddd25c91ddbfee26ec19f0a3c4a21b1b1eccfdfcdfa03014db",
        "94": "67535d66a19a44604b6138c7b8efba236f07fadfa8e4bed08e709b32ed6de072",
        "96": "8302b042df63cc470b18efb7b008f368b0edb6aa2223d2a18c6d65d6739745ba"
    }
}


def generate_one(source, overlaplow, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert j not in low and bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(2, 6)] and bank[(j-(2*n+s))//2] == j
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
    for k in range(2, 6):
        generate_one(source, overlaplow, out, start+2*k)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "overlaplow", "out"):
        parser.add_argument(name, type=Path)
    a = parser.parse_args()
    generate(a.source, a.overlaplow, a.out)
