#!/usr/bin/env python3
"""CI driver for the finite Euler-Maclaurin expression (compact custody).

  prepare PROJECT EVIDENCE          authenticate inputs, generate, replay, check hashes
  compile PROJECT EVIDENCE K        compile dependencies and shard K's modules
  collect SHARDS_DIR PREPARED OUT   audit every shard and write compact custody
Batch selection: bulk/PSI_BATCH.json {"batch":NAME,"js":[...],"shards":n}.
"""
import json,resource,shutil,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import bulk_trig_ci as T

F,B=T.F,T.B
LOGC="custody/cr-alp-bulk-log/L001-run-46220141099-attempt-1/"
AT="custody/cr-alp-bulk-atan/A001-run-46217564676-attempt-1/"
PILOT_DATA="custody/cr-alp-lean-03b2b2b2a-signed-pilot/run-46106226926-attempt-1/signed-pilot.json"
LOG_DATA=T.C3+"prime-log-traces.json"
PI_DATA=T.C2+"constant-traces.json"
OWN=[str(F/x) for x in ("BulkPsiReceiver.lean","generate_bulk_psi.py","redteam_bulk_psi.js","bulk_psi_ci.py")]
ORDER=T.ORDER+["BulkAtanReceiver","BulkLogReceiver","BulkPsiReceiver","PsiBer"]
AUDITED=dict(T.AUDITED,BulkAtanReceiver=3,BulkLogReceiver=3,BulkPsiReceiver=6)
LIMIT="40m"

def cfg():return json.loads((B/"PSI_BATCH.json").read_text())

def inputs():
    drop={str(F/x) for x in ("generate_bulk_trig.py","redteam_bulk_trig.js")}
    drop|={T.CP+"receipts.json"}
    dep=[str(F/x) for x in ("BulkAtanReceiver.lean","BulkLogReceiver.lean","generate_bulk_atan.py","generate_bulk_log.py")]
    dep+=[str(B/"A001.sha256"),str(B/"L001.sha256"),PILOT_DATA,AT+"receipts.json",LOGC+"receipts.json"]
    return [p for p in T.inputs() if p not in drop]+dep+OWN+[str(B/"PSI_BATCH.json")]

def manifest(path):return dict(reversed(l.split("  ")) for l in Path(path).read_text().splitlines())

def prepare(project,evidence):
    project,evidence=Path(project),Path(evidence);project.mkdir(parents=True,exist_ok=True);evidence.mkdir(parents=True,exist_ok=True)
    c=cfg();name=c["batch"];js=c["js"]
    pins=manifest(B/(name+".inputs"))
    assert sorted(pins)==sorted(inputs()),"input list differs"
    for p,h in pins.items():assert T.blob(p)==h,"input changed: "+p
    assert json.loads(Path(AT+"receipts.json").read_text())["status"]=="NATIVE_BULK_ATAN_PASS"
    assert json.loads(Path(LOGC+"receipts.json").read_text())["status"]=="NATIVE_BULK_LOG_PASS"
    # Regenerate the accepted arctangent and logarithm modules and require their reviewed hashes.
    for kind,args,man,prefix in (("atan",[PI_DATA,PILOT_DATA],B/"A001.sha256","Atan"),("log",[PI_DATA,LOG_DATA],B/"L001.sha256","Log")):
        d=project/("_"+kind)
        subprocess.run([sys.executable,str(F/f"generate_bulk_{kind}.py"),T.SRC,str(d),*args],check=True)
        assert (d/"generated.sha256").read_text()==man.read_text(),kind+" modules differ from accepted batch"
        for j in js:shutil.copy(d/f"{prefix}J{j:03d}.lean",project)
        shutil.rmtree(d)
    subprocess.run([sys.executable,str(F/"generate_bulk_psi.py"),T.SRC,str(project),PI_DATA,*map(str,js)],check=True)
    assert (project/"generated.sha256").read_text()==(B/(name+".sha256")).read_text(),"generated hashes differ from reviewed manifest"
    out=subprocess.run(["node",str(F/"redteam_bulk_psi.js"),PI_DATA,str(project/"psi-results.json")],check=True,capture_output=True,text=True).stdout
    assert json.loads(out)["status"]=="INDEPENDENT_BULK_PSI_PASS"
    (evidence/"redteam-replay.json").write_text(out)
    for m in T.LOCAL+["BulkAtanReceiver","BulkLogReceiver","BulkPsiReceiver"]:shutil.copy(F/(m+".lean"),project)
    for d,ms in T.GENERATED.items():
        for m in ms:shutil.copy(d+m+".lean",project)
    for x in ("lean-toolchain","lakefile.toml","lake-manifest.json"):shutil.copy(T.TC+x,project);shutil.copy(T.TC+x,evidence)
    for p in [project/"psi-results.json",project/"generated.sha256",B/"PSI_BATCH.json",B/(name+".inputs"),B/(name+"_REDTEAM.md")]+[Path(p) for p in OWN]:
        shutil.copy(p,evidence)
    print("prepared",name,len(js),"frequencies")

def compile_(project,evidence,shard):
    project,evidence=Path(project),Path(evidence);shard=int(shard);c=cfg();js=c["js"][shard::c["shards"]]
    (project/".lake/build/lib/lean").mkdir(parents=True,exist_ok=True)
    def lean(mod):
        start=time.time()
        r=subprocess.run(["timeout",LIMIT,"lake","env","lean","-o",f".lake/build/lib/lean/{mod}.olean",mod+".lean"],cwd=project,capture_output=True,text=True)
        return r.returncode,r.stdout+r.stderr,round(time.time()-start,1)
    def record(mod,rc,log,secs,count):
        return dict(T.audit((project/(mod+".lean")).read_text(),log,rc,count),seconds=secs,source_sha256=T.sha(project/(mod+".lean")))
    result={"shard":shard,"modules":{}};ok=True
    for mod in ORDER:
        rc,log,secs=lean(mod)
        (evidence/(mod+".log")).write_text(log[-200000:])
        if mod in AUDITED:result["modules"][mod]=record(mod,rc,log,secs,AUDITED[mod])
        print(mod,rc,secs,flush=True)
        if rc!=0 or (mod in AUDITED and result["modules"][mod]["status"]!="PASS"):
            print(log[:6000]);ok=False;break
    def one(mod):
        if not ok:return mod,{"status":"BLOCKED","issues":["dependency failed"]}
        rc,log,secs=lean(mod)
        (evidence/(mod+".log")).write_text(log[:100000])
        r=record(mod,rc,log,secs,1)
        print(mod,r["status"],secs,flush=True)
        if r["status"]!="PASS":
            errs=[l for l in log.splitlines() if "error" in l]
            print("exit",rc,"\n"+"\n".join(errs)[:3000],flush=True)
        return mod,r
    with ThreadPoolExecutor(max_workers=3) as pool:
        for mod,r in pool.map(one,[f"{k}J{j:03d}" for j in js for k in ("Atan","Log")]):result["modules"][mod]=r
    def psi(j):
        mod=f"PsiJ{j:03d}"
        if any(result["modules"].get(f"{k}J{j:03d}",{}).get("status")!="PASS" for k in ("Atan","Log")):
            return mod,{"status":"BLOCKED","issues":["input module failed"]}
        return one(mod)
    with ThreadPoolExecutor(max_workers=c.get("psi_parallel",1)) as pool:
        for mod,r in pool.map(psi,js):result["modules"][mod]=r
    result["max_child_rss_kb"]=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    (evidence/"shard.json").write_text(json.dumps(result,indent=1)+"\n")

def collect(shards,prepared,out):
    shards,prepared,out=Path(shards),Path(prepared),Path(out);out.mkdir(parents=True,exist_ok=True)
    c=cfg();man=manifest(B/(c["batch"]+".sha256"))
    accepted=dict(manifest(B/"A001.sha256"),**{k:v for k,v in manifest(B/"L001.sha256").items() if k.endswith(".lean")})
    shutil.copytree(prepared,out,dirs_exist_ok=True);(out/"logs").mkdir(exist_ok=True)
    mods={};issues=[];info=[]
    for k in range(c["shards"]):
        d=shards/f"bulk-psi-shard-{k}"
        if not (d/"shard.json").exists():issues.append(f"shard {k}: no result");continue
        r=json.loads((d/"shard.json").read_text());m=r["modules"]
        for dep in AUDITED:
            if m.get(dep,{}).get("status")!="PASS":issues.append(f"shard {k}: {dep} not passed")
            elif m[dep]["source_sha256"]!=T.sha(F/(dep+".lean")):issues.append(f"shard {k}: {dep} source differs")
            if (d/(dep+".log")).exists():shutil.copy(d/(dep+".log"),out/"logs"/f"shard{k}-{dep}.log")
        for j in c["js"][k::c["shards"]]:
            for kind in ("Atan","Log","Psi"):
                mod=f"{kind}J{j:03d}";v=m.get(mod)
                if v is None:issues.append(mod+": missing");continue
                want=(man if kind=="Psi" else accepted)[mod+".lean"]
                if v.get("status")=="PASS" and v["source_sha256"]!=want:issues.append(mod+": source differs from manifest")
                mods[mod]=v
                if (d/(mod+".log")).exists():shutil.copy(d/(mod+".log"),out/"logs"/(mod+".log"))
        info.append({"shard":k,"max_child_rss_kb":r.get("max_child_rss_kb"),"dependencies":{a:m.get(a) for a in AUDITED}})
    want=[f"{kind}J{j:03d}" for j in c["js"] for kind in ("Atan","Log","Psi")]
    issues+=[m+": not passed" for m in want if mods.get(m,{}).get("status")!="PASS"]
    status="NATIVE_BULK_PSI_PASS" if not issues else "PARTIAL_OR_FAILED"
    passed=sum(1 for m,v in mods.items() if m.startswith("Psi") and v.get("status")=="PASS")
    (out/"receipts.json").write_text(json.dumps({"status":status,"batch":c,"frequencies_expected":len(c["js"]),"frequencies_passed":passed,
        "issues":issues,"shards":info,"modules":mods,"scope":"Finite Euler-Maclaurin expression (shift 512, 90 terms) of psi_pair(1/4, nu_j/2) for the listed j only. Not proved: that the expression approximates digamma/trigamma, the 10^-290 remainder bound, equality of the listed B_{2m} with Mathlib bernoulli, coefficient formulas, tails or positivity."},indent=1)+"\n")
    print(status,passed,"/",len(c["js"]));print("\n".join(issues[:20]))
    for m in want:print(m,mods.get(m,{}).get("seconds"))

if __name__=="__main__":
    if sys.argv[1]=="pins":print("".join(f"{T.blob(p)}  {p}\n" for p in inputs()),end="")
    else:{"prepare":prepare,"compile":compile_,"collect":collect}[sys.argv[1]](*sys.argv[2:])
