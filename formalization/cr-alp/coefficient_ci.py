#!/usr/bin/env python3
"""Compile and audit the coefficient series identities; write compact custody.

  coefficient_ci.py PROJECT OUT     (PROJECT already has the pinned toolchain and Mathlib)
"""
import json,shutil,subprocess,sys,time
from pathlib import Path
import bulk_trig_ci as T

F=T.F
MODS={"DigammaBound":4,"CoefficientSeries":7}
project,out=Path(sys.argv[1]),Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True);(out/"logs").mkdir(exist_ok=True)
(project/".lake/build/lib/lean").mkdir(parents=True,exist_ok=True)
result={}
for mod,count in MODS.items():
    shutil.copy(F/(mod+".lean"),project);shutil.copy(F/(mod+".lean"),out)
    start=time.time()
    r=subprocess.run(["timeout","40m","lake","env","lean","-o",f".lake/build/lib/lean/{mod}.olean",mod+".lean"],cwd=project,capture_output=True,text=True)
    log=r.stdout+r.stderr;(out/"logs"/(mod+".log")).write_text(log)
    result[mod]=dict(T.audit((project/(mod+".lean")).read_text(),log,r.returncode,count),seconds=round(time.time()-start,1),source_sha256=T.sha(F/(mod+".lean")))
    print(mod,result[mod]["status"],result[mod]["issues"][:5])
    if result[mod]["status"]!="PASS":break
for x in ("lean-toolchain","lakefile.toml","lake-manifest.json"):shutil.copy(T.TC+x,out)
shutil.copy(F/"coefficient_ci.py",out);shutil.copy(F/"bulk/S001_REDTEAM.md",out)
status="NATIVE_COEFFICIENT_SERIES_PASS" if all(result.get(m,{}).get("status")=="PASS" for m in MODS) else "FAILED"
(out/"receipts.json").write_text(json.dumps({"status":status,"batch":"S001","modules":result,
    "scope":"Series identities for R, R2, the Gamma symbol, S1, S2, S4 and the 256-row exponential tail bound for coefficients bounded by 100. Not proved: that the program's entry formulas equal the Weil form, that its coefficients obey the bound 100, interval assembly of the matrices, other tails or positivity."},indent=1)+"\n")
print(status)
