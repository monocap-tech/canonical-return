#!/usr/bin/env python3
"""Compile and audit the conditional assembly; write compact custody.

  assembly_ci.py PROJECT OUT     (PROJECT already has the pinned toolchain and Mathlib)
"""
import json,shutil,subprocess,sys,time
from pathlib import Path
import bulk_trig_ci as T

F=T.F
MODS={"Receiver":6,"Assembly":11}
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
shutil.copy(F/"assembly_ci.py",out);shutil.copy(F/"bulk/T001_REDTEAM.md",out)
status="NATIVE_CONDITIONAL_ASSEMBLY_PASS" if all(result.get(m,{}).get("status")=="PASS" for m in MODS) else "FAILED"
(out/"receipts.json").write_text(json.dumps({"status":status,"batch":"T001","modules":result,
    "scope":"CONDITIONAL theorem: fixed-collar coercivity for real functions of the log domain, assuming every field of CRALP.Assembly.Unproven. No hypothesis about the actual Weil objects is discharged. Not the final gate item, no admission, no complex functions, no global or RH statement."},indent=1)+"\n")
print(status)
