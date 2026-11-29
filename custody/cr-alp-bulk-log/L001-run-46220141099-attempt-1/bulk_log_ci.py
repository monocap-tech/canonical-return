#!/usr/bin/env python3
"""CI driver for the 85 shifted logarithms (compact custody).

  prepare PROJECT EVIDENCE          authenticate inputs, generate, replay, check hashes
  compile PROJECT EVIDENCE K        compile dependencies and shard K's frequency modules
  collect SHARDS_DIR PREPARED OUT   audit every shard and write compact custody
"""
import json,resource,shutil,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import bulk_trig_ci as T

F,B=T.F,T.B
AT="custody/cr-alp-bulk-atan/A001-run-46217564676-attempt-1/"
LOG_DATA=T.C3+"prime-log-traces.json"
PI_DATA=T.C2+"constant-traces.json"
NAME="L001";SHARDS=5
OWN=[str(F/x) for x in ("BulkLogReceiver.lean","generate_bulk_log.py","redteam_bulk_log.js","bulk_log_ci.py")]
ORDER=T.ORDER+["BulkAtanReceiver","BulkLogReceiver"]
AUDITED=dict(T.AUDITED,BulkAtanReceiver=3,BulkLogReceiver=3)
MODS=[f"LogJ{j:03d}" for j in range(1,86)]

def inputs():
    drop={str(F/x) for x in ("generate_bulk_trig.py","redteam_bulk_trig.js")}
    drop|={T.CP+"receipts.json"}
    return [p for p in T.inputs() if p not in drop]+[str(F/"BulkAtanReceiver.lean")]+OWN+[AT+"receipts.json"]

def prepare(project,evidence):
    project,evidence=Path(project),Path(evidence);project.mkdir(parents=True,exist_ok=True);evidence.mkdir(parents=True,exist_ok=True)
    pins=dict(reversed(l.split("  ")) for l in (B/(NAME+".inputs")).read_text().splitlines())
    assert sorted(pins)==sorted(inputs()),"input list differs"
    for p,h in pins.items():assert T.blob(p)==h,"input changed: "+p
    assert json.loads(Path(AT+"receipts.json").read_text())["status"]=="NATIVE_BULK_ATAN_PASS"
    subprocess.run([sys.executable,str(F/"generate_bulk_log.py"),T.SRC,str(project),PI_DATA,LOG_DATA],check=True)
    assert (project/"generated.sha256").read_text()==(B/(NAME+".sha256")).read_text(),"generated hashes differ from reviewed manifest"
    out=subprocess.run(["node",str(F/"redteam_bulk_log.js"),PI_DATA,str(project/"log-results.json")],check=True,capture_output=True,text=True).stdout
    assert json.loads(out)["status"]=="INDEPENDENT_BULK_LOG_PASS"
    (evidence/"redteam-replay.json").write_text(out)
    for m in T.LOCAL+["BulkAtanReceiver","BulkLogReceiver"]:shutil.copy(F/(m+".lean"),project)
    for d,ms in T.GENERATED.items():
        for m in ms:shutil.copy(d+m+".lean",project)
    for x in ("lean-toolchain","lakefile.toml","lake-manifest.json"):shutil.copy(T.TC+x,project);shutil.copy(T.TC+x,evidence)
    for p in [project/"log-results.json",project/"generated.sha256",B/(NAME+".inputs"),B/(NAME+"_REDTEAM.md")]+[Path(p) for p in OWN]:
        shutil.copy(p,evidence)
    print("prepared",NAME,len(MODS),"frequency modules")

def compile_(project,evidence,shard):
    project,evidence=Path(project),Path(evidence);shard=int(shard);mine=MODS[shard::SHARDS]
    (project/".lake/build/lib/lean").mkdir(parents=True,exist_ok=True)
    def lean(mod):
        start=time.time()
        r=subprocess.run(["timeout","15m","lake","env","lean","-o",f".lake/build/lib/lean/{mod}.olean",mod+".lean"],cwd=project,capture_output=True,text=True)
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
        if r["status"]!="PASS":print("\n".join(l for l in log.splitlines() if "error" in l)[:3000],flush=True)
        return mod,r
    with ThreadPoolExecutor(max_workers=3) as pool:
        for mod,r in pool.map(one,mine):result["modules"][mod]=r
    result["max_child_rss_kb"]=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    (evidence/"shard.json").write_text(json.dumps(result,indent=1)+"\n")

def collect(shards,prepared,out):
    shards,prepared,out=Path(shards),Path(prepared),Path(out);out.mkdir(parents=True,exist_ok=True)
    manifest=dict(reversed(l.split("  ")) for l in (B/(NAME+".sha256")).read_text().splitlines())
    shutil.copytree(prepared,out,dirs_exist_ok=True);(out/"logs").mkdir(exist_ok=True)
    freqs={};issues=[];info=[]
    for k in range(SHARDS):
        d=shards/f"bulk-log-shard-{k}"
        if not (d/"shard.json").exists():issues.append(f"shard {k}: no result");continue
        r=json.loads((d/"shard.json").read_text());m=r["modules"]
        for dep in AUDITED:
            if m.get(dep,{}).get("status")!="PASS":issues.append(f"shard {k}: {dep} not passed")
            elif m[dep]["source_sha256"]!=T.sha(F/(dep+".lean")):issues.append(f"shard {k}: {dep} source differs")
            if (d/(dep+".log")).exists():shutil.copy(d/(dep+".log"),out/"logs"/f"shard{k}-{dep}.log")
        for mod in MODS[k::SHARDS]:
            v=m.get(mod)
            if v is None:issues.append(mod+": missing");continue
            if v.get("status")=="PASS" and v["source_sha256"]!=manifest[mod+".lean"]:issues.append(mod+": source differs from manifest")
            freqs[mod]=v
            if (d/(mod+".log")).exists():shutil.copy(d/(mod+".log"),out/"logs"/(mod+".log"))
        info.append({"shard":k,"max_child_rss_kb":r.get("max_child_rss_kb"),"dependencies":{a:m.get(a) for a in AUDITED}})
    passed=sorted(m for m,v in freqs.items() if v.get("status")=="PASS")
    issues+=[m+": not passed" for m in MODS if m not in passed]
    status="NATIVE_BULK_LOG_PASS" if not issues and len(passed)==len(MODS) else "PARTIAL_OR_FAILED"
    (out/"receipts.json").write_text(json.dumps({"status":status,"batch":NAME,"frequencies_expected":len(MODS),"frequencies_passed":len(passed),
        "issues":issues,"shards":info,"frequencies":freqs,"scope":"Original 046 logarithm log((2049/4)^2+(j*pi/2.2/2)^2)/2, j=1..85, only; no aggregate theorem, Gamma enclosure, coefficient formula or tail claim."},indent=1)+"\n")
    print(status,len(passed),"/",len(MODS));print("\n".join(issues[:20]))

if __name__=="__main__":
    if sys.argv[1]=="pins":print("".join(f"{T.blob(p)}  {p}\n" for p in inputs()),end="")
    else:{"prepare":prepare,"compile":compile_,"collect":collect}[sys.argv[1]](*sys.argv[2:])
