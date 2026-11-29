#!/usr/bin/env python3
"""Compile and audit the comparison inequality on the whole tail (core); write compact custody.

  tail_ci.py PROJECT OUT BANDS_JSON     (PROJECT already has the pinned toolchain and Mathlib)
"""
import json,shutil,subprocess,sys,time
from pathlib import Path
import bulk_trig_ci as T

F=T.F
MODS={"Receiver":6,"Assembly":11,"DigammaBound":4,"CoefficientSeries":7,"GammaSine":5,"BoundaryBound":4,"PrimeNorm":3,"Comparator":4,"TailCore":3}
project,out=Path(sys.argv[1]),Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True);(out/"logs").mkdir(exist_ok=True)
(project/".lake/build/lib/lean").mkdir(parents=True,exist_ok=True)
subprocess.run([sys.executable,str(F/"generate_comparator.py"),sys.argv[3],str(F/"Comparator.template.lean"),str(project/"Comparator.generated")],check=True)
assert (project/"Comparator.generated").read_text()==(F/"Comparator.lean").read_text(),"Comparator.lean differs from the generator output"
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
shutil.copy(F/"tail_ci.py",out)
for x in ("generate_comparator.py","Comparator.template.lean"):shutil.copy(F/x,out)
status="NATIVE_TAIL_CORE_PASS" if all(result.get(m,{}).get("status")=="PASS" for m in MODS) else "FAILED"
(out/"receipts.json").write_text(json.dumps({"status":status,"modules":result,
    "scope":"Comparison inequality and floor for every tail element, with Plancherel and Gamma integrability of that element as hypotheses. Not yet connected to the log domain or the sector fields."},indent=1)+"\n")
print(status)
