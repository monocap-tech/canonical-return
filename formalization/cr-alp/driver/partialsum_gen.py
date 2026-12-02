#!/usr/bin/env python3
"""DR006-A1: bounded original finite accumulation, one low mode and pole only.
No claim of full CC, Gram, Emat or Checks is made.
"""
import argparse
import json
from pathlib import Path
from driver_gen import load
from polerow_gen import sha, PINS, TYPED, LOW

POLE = {
    "1": "c3865ca73cc5542c21ce436e8c731c268e846de4c773ccf172dd426476ce7be5",
    "2": "e2ed407d4a586d84f0b30a55360d124589b512a93301936372da6ab52e9cbda2",
}

def generate(source, typed, lowphysical, polephysical, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s = int(sector)
    p = f"S{s}"
    n = len(low)
    F = "evenFrame" if s == 1 else "oddFrame"
    e = "true" if s == 1 else "false"
    side = "even" if s == 1 else "odd"
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s,851,2))
    assert sha(typed / f"{p}Typed.lean") == TYPED[sector]
    assert sha(lowphysical / f"{p}LowPhysical.lean") == LOW[sector]
    assert sha(polephysical / f"{p}PolePhysical.lean") == POLE[sector]
    L = [f"import {p}PolePhysical", "import SumSound",
         "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
         "namespace CRALP.Driver",
         "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Assemble"]
    names = []
    for kind, entry in [("B", "bE"), ("C", "cE")]:
        r = f"{p}physical{kind}"
        pole = f"{p}physicalPole{kind}"
        E = f"({entry} {e})"
        row = f"(fun k => rowv {F} {E} (yv {p}typedY k) (some {s}))"
        prow = f"(fun k => rowv {F} {E} (yv {p}typedY k) none)"
        mom = f"(lowMom {F} {p}m)"
        real_mom = f"cl {F} {p}m"
        real_row = f"rowv {F} {E} (yv {p}typedY k) (some {s})"
        real_pole = f"rowv {F} {E} (yv {p}typedY k) none"
        partial = f"{p}partial{kind}"
        weighted = f"{p}weighted{kind}"
        L += [
            f"def {weighted} := sumScaled [({mom}, {r})] (zeros {n})",
            f"theorem {weighted}_sound : VEncl {n} {weighted} (fun k => {real_mom} * {real_row}) := by",
            f"  have h := venc_addScaled (venc_zeros {n}) (lowMom_sound {F} {side}LowOk {p}m) {r}_sound",
            f"  simpa only [{weighted}, sumScaled, zipF_eq, zero_add] using h",
            f"def {partial} := cmatBox {n} [] [({mom}, {r})] {pole} {p}typedKap",
            f"theorem {partial}_sound : MEncl {n} {n} {partial} (fun i k => kap {F} (yv {p}typedY i) * ({real_mom} * {real_row} - {real_pole})) := by",
            f"  have h := venc_zip gsub {weighted}_sound {pole}_sound (fun _ _ _ _ a b => encl_sub a b)",
            f"  have R := menc_addOuter (menc_zmat {n} {n}) {p}typedKap_sound h",
            f"  simpa only [{partial}, cmatBox, List.map_nil, sumOuter, addOuter_eq, zero_add, ← {weighted}] using R",
        ]
        names += [f"weighted{kind}_sound", f"partial{kind}_sound"]
    L += ["end CRALP.Driver"] + [f"#print axioms CRALP.Driver.{p}{name}" for name in names]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{p}PartialSum.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps(dict(sector=sector, input_sha256=digest, source_sha256=sha(dest),
                          typed_sha256=TYPED[sector], lowphysical_sha256=LOW[sector],
                          polephysical_sha256=POLE[sector], low_modes=1, pole_modes=1,
                          bank_modes=0, columns=n, declarations=names, status="SOURCE_ONLY")))

if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "typed", "lowphysical", "polephysical", "out"):
        a.add_argument(arg, type=Path)
    args = a.parse_args()
    generate(args.source, args.typed, args.lowphysical, args.polephysical, args.out)
