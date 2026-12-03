#!/usr/bin/env python3
"""DR006-A2.1: exact frozen trial-vector point enclosures; no tail or admission claim."""
import argparse
import json
from pathlib import Path
from driver_gen import load, literal
from polerow_gen import sha, PINS, TYPED

def generate(source, root, typed, out):
    sector, low, bank, data, digest = load(source)
    assert digest == PINS[sector]
    s = int(sector)
    p = f"S{s}"
    n, N = len(low), len(bank)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s,851,2))
    assert sha(typed / f"{p}Typed.lean") == TYPED[sector]
    m = json.loads((root / "manifest.json").read_bytes())
    assert m["source_sha256"] == digest and m["sector"] == sector
    assert m["slice"] == 1
    v = root / f"{p}Vectors.lean"
    assert sha(v) == m["files_sha256"][v.name]
    for key in ("q", "d", "lam"):
        assert f"def {p}{key} : List Int := {literal(data[key])}" in v.read_text().splitlines()
    assert f"def {p}mu : Int := {data['mu']}" in v.read_text().splitlines()
    L = [f"import {p}Typed", "import SumSound",
         "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
         "namespace CRALP.Driver", "open CRALP.Pilot CRALP.Rows"]
    names = []
    for key, count in (("q",N), ("d",n), ("lam",n), ("mu",1)):
        a = f"{p}{key}"
        arr = a if key != "mu" else f"[{a}]"
        tag = f"{p}trial{key}"
        L += [f"def {tag}Int : List Int := {arr}",
              f"noncomputable def {tag}Real (i : Fin {count}) : ℝ := ({tag}Int.getD i.val 0 : ℝ) / gS",
              f"def {tag}Box := points {tag}Int",
              f"theorem {tag}Length : {tag}Int.length = {count} := by decide +kernel",
              f"theorem {tag}Sound (i : Fin {count}) : Encl ({tag}Box.getD i.val ⟨0, 0⟩) ({tag}Real i) := by",
              f"  exact (points_sound {tag}Int {tag}Length).2 i.val i.isLt"]
        names += [f"trial{key}Length",f"trial{key}Sound"]
    L += ["end CRALP.Driver"] + [f"#print axioms CRALP.Driver.{p}{name}" for name in names]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{p}Trial.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps(dict(sector=sector,input_sha256=digest,source_sha256=sha(dest),
                          vectors_sha256=sha(v),typed_sha256=TYPED[sector],
                          q_length=N,d_length=n,lam_length=n,mu_length=1,
                          declarations=names,status="SOURCE_ONLY")))

if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    for arg in ("source","root","typed","out"):
        a.add_argument(arg,type=Path)
    args = a.parse_args()
    generate(args.source,args.root,args.typed,args.out)
