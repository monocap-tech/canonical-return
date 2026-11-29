#!/usr/bin/env python3
"""Compile and audit the boundary bound; write compact custody.

  boundary_ci.py PROJECT OUT     (PROJECT already has the pinned toolchain and Mathlib)
"""
import json,shutil,subprocess,sys,time
from pathlib import Path
import bulk_trig_ci as T

F=T.F
MODS={"Receiver":6,"Assembly":11,"DigammaBound":4,"CoefficientSeries":7,"GammaSine":5,"BoundaryBound":4}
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
shutil.copy(F/"boundary_ci.py",out)
status="NATIVE_BOUNDARY_BOUND_PASS" if all(result.get(m,{}).get("status")=="PASS" for m in MODS) else "FAILED"
(out/"receipts.json").write_text(json.dumps({"status":status,"modules":result,
    "scope":"Upper bound for the boundary series on pole-null one-parity finite sine combinations with j >= 86, and the resulting lower bound for the Gamma term in terms of gammaBracket at the mode frequencies. No digamma lower bound, no band values, no passage to infinite combinations, no positivity of the form, no admission."},indent=1)+"\n")
print(status)
