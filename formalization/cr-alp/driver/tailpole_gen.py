#!/usr/bin/env python3
"""DR006-A2.2: original pole response and tail moment at 851/852."""
import argparse
import json
from pathlib import Path
from driver_gen import load
from polerow_gen import sha, PINS

FREQ = {
    "1": "b7dc98216439294f97e5450d7f9af51a60cbb1d739dc600bad667474479bdbf6",
    "2": "83eab88a123f39ef78ec8b6bc557e2bbf25e1e3a364d428850023bb598d1b52b",
}

def generate(source, tailfreq, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s = int(sector)
    j = 850 + s
    assert j not in low and j not in bank and j < 2049
    p, e = f"S{s}", "true" if s == 1 else "false"
    F = "evenFrame" if s == 1 else "oddFrame"
    t = f"{p}TailFreq{j}"
    assert sha(tailfreq / f"{t}.lean") == FREQ[sector]
    name = f"{p}TailPole{j}"
    L = [
        f"import {t}", "import RowSound",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows",
        f"def {name}Cm : Box := cmBox {e} {t}.v",
        f"theorem {name}CmOk : cmOk {t}.v = true := by decide +kernel",
        f"theorem {name}CmSound : Encl {name}Cm (CRALP.GammaEntries.cm {e} {j}) :=",
        f"  cm_sound {e} {j} {t}Boxes.1 {name}CmOk",
        f"def {name}Response : Box := prowBox {e} (bmB {e}) {name}Cm {t}_bp",
        f"theorem {name}ResponseSound : Encl {name}Response (prow {F} {j}) :=",
        f"  prow_sound {F} {j} (CRALP.Freq.encl_bm {e}) {name}CmSound {t}Entries.2.2.1",
        "end CRALP.Driver",
        f"#print axioms CRALP.Driver.{name}CmOk",
        f"#print axioms CRALP.Driver.{name}CmSound",
        f"#print axioms CRALP.Driver.{name}ResponseSound",
    ]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{name}.lean"
    if dest.exists(): raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps(dict(sector=sector,frequency=j,input_sha256=digest,
      tailfreq_sha256=FREQ[sector],source_sha256=sha(dest),
      response_coefficients=0,residual_coefficients=0,status="SOURCE_ONLY",
      CR_ALP_admitted=False),sort_keys=True))

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("source","tailfreq","out"): parser.add_argument(name,type=Path)
    a=parser.parse_args()
    generate(a.source,a.tailfreq,a.out)
