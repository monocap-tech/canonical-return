#!/usr/bin/env python3
"""DR006-A2.2: original pole responses for next four bank-tail overlap modes per sector.

Generated source requires native compilation and axiom audit.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS

OVERLAP_LOW = {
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


def generate_one(source, overlaplow, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert j not in low and bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(6, 10)] and bank[(j-(2*n+s))//2] == j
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
    for k in range(6, 10):
        generate_one(source, overlaplow, out, start+2*k)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "overlaplow", "out"):
        parser.add_argument(name, type=Path)
    a = parser.parse_args()
    generate(a.source, a.overlaplow, a.out)
