#!/usr/bin/env python3
"""Rebuild CR-ALP-049's rational trial inverse V exactly as cr_alp_049_trial_inverse.py
does: 046's bank cut to 10^100, mpmath (dps 85) Cholesky, V = (L^T)^-1 rounded to 10^-55.
Writes congruence049_V.json next to this file (or checks it with --check).
Needs mpmath; the Lean generator does not.
"""
import sys,json,io,contextlib
from pathlib import Path
import mpmath as mp
F_=Path(__file__).resolve().parent
sys.path.insert(0,str(F_))
with contextlib.redirect_stdout(io.StringIO()):
    sys.argv=[sys.argv[0],"/dev/null"]+sys.argv[1:]
mp.mp.dps=85
src=(F_/"generate_congruence049.py").read_text().split("# 049's own energy congruence")[0]
src=src.replace('V={int(k):v for k,v in json.loads((F_/"congruence049_V.json").read_text()).items()}\n','')
check="--check" in sys.argv
ns={"__file__":str(F_/"generate_congruence049.py")};exec(src,ns)
S1=10**100;dv=ns["S"]//S1;ce=ns["ce"];out={}
for bl in ns["bank"]:
    H=mp.matrix([[mp.mpf(l//dv+ce(h,dv))/(2*S1) for l,h in r] for r in bl['H']])
    Vi=mp.cholesky(H).T**-1;n=len(bl['ids'])
    out[str(bl['parity'])]=[[int(mp.nint(Vi[i,j]*10**55)) for j in range(n)] for i in range(n)]
path=F_/"congruence049_V.json"
if check:
    assert json.loads(path.read_text())==out;print("congruence049_V.json matches the rebuild")
else:
    path.write_text(json.dumps(out));print("wrote",path)
