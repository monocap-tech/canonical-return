#!/usr/bin/env python3
"""Compile and audit the whole-tail comparison against the pinned RETURN closure.

  tail_wire_ci.py WL OUT     (WL is the weil-lab checkout with its RETURN modules built)
"""
import json,shutil,subprocess,sys,time
from pathlib import Path
import bulk_trig_ci as T

F=T.F
MODS={"Receiver":6,"Assembly":11,"ReturnBridge":7,"Attachment":10,"DigammaBound":4,"CoefficientSeries":7,"GammaSine":5,"BoundaryBound":4,"PrimeNorm":3,"Comparator":4,"TailCore":3,"TailWire":4,"Short":8,"Reduce":5,"Entries":14,"GammaEntries":5,"PoleGamma":7,"Assemble":8,"Represent":10,"FarCoeff":5,"FarSeries":7,"FarOsc":3,"FarPole":7,"FarMatrix":3,"Checks":4}
wl,out=Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve();out.mkdir(parents=True,exist_ok=True);(out/"logs").mkdir(exist_ok=True)
work=wl/"cralp";work.mkdir(exist_ok=True)
result={}
for mod,count in MODS.items():
    shutil.copy(F/(mod+".lean"),work);shutil.copy(F/(mod+".lean"),out)
    start=time.time()
    cmd=f'LEAN_PATH="{work}:$LEAN_PATH" timeout 40m lean -R cralp -o cralp/{mod}.olean cralp/{mod}.lean'
    r=subprocess.run(["lake","env","bash","-c",cmd],cwd=wl,capture_output=True,text=True)
    log=r.stdout+r.stderr;(out/"logs"/(mod+".log")).write_text(log)
    result[mod]=dict(T.audit((work/(mod+".lean")).read_text(),log,r.returncode,count),seconds=round(time.time()-start,1),source_sha256=T.sha(F/(mod+".lean")))
    print(mod,result[mod]["status"],result[mod]["issues"][:5])
    if result[mod]["status"]!="PASS":break
for x in ("lean-toolchain","lake-manifest.json"):shutil.copy(wl/x,out)
shutil.copy(F/"tail_wire_ci.py",out)
status="NATIVE_TAIL_WIRE_PASS" if all(result.get(m,{}).get("status")=="PASS" for m in MODS) else "FAILED"
(out/"receipts.json").write_text(json.dumps({"status":status,"modules":result,
    "scope":"Comparison form on the log domain with floor 51/200 and comparator property on both parity tails; short fields proved and the two tail inequalities reduced to coefficient statements; final theorem conditional on the Coeffs inputs only. All sine and pole entries of the form proved in the shapes of the 046 program. The form and the tail correction expressed on the sector generators, with coefficient vectors of the four fields. The two representation identities and their square summability proved with defined coefficients; final theorem conditional on the Bounds inputs. No admission."},indent=1)+"\n")
print(status)
