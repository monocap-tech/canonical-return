#!/usr/bin/env python3
"""CI driver for the four real-argument expressions and the Bernoulli identification.

  prepare PROJECT EVIDENCE          authenticate inputs, generate, replay, check hashes
  compile PROJECT EVIDENCE 0        compile everything
  collect SHARDS_DIR PREPARED OUT   audit and write compact custody
"""
import json,resource,shutil,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import bulk_trig_ci as T

F,B=T.F,T.B
NAME="R001"
FREQ="custody/cr-alp-bulk-psi/F001-run-46225228390-attempt-1/"
LOG_DATA=T.C3+"prime-log-traces.json"
PI_DATA=T.C2+"constant-traces.json"
OWN=[str(F/x) for x in ("BulkPsiRealReceiver.lean","generate_psi_real.py","redteam_psi_real.js","bulk_psireal_ci.py")]
MODS=[f"PsiRealA{a}" for a in (1,4,5,6)]
ORDER=T.ORDER+["BulkAtanReceiver","BulkLogReceiver","BulkPsiReceiver","PsiBer","PsiBerLink","BulkPsiRealReceiver"]
AUDITED=dict(T.AUDITED,BulkAtanReceiver=3,BulkLogReceiver=3,BulkPsiReceiver=6,PsiBerLink=7,BulkPsiRealReceiver=3)
GEN_DEPS=("PsiBerLink",)

def inputs():
    drop={str(F/x) for x in ("generate_bulk_trig.py","redteam_bulk_trig.js")}
    drop|={T.CP+"receipts.json"}
    dep=[str(F/x) for x in ("BulkAtanReceiver.lean","BulkLogReceiver.lean","BulkPsiReceiver.lean","generate_bulk_psi.py")]
    dep+=[str(B/"F001.sha256"),FREQ+"receipts.json"]
    return [p for p in T.inputs() if p not in drop]+dep+OWN

def manifest(path):return dict(reversed(l.split("  ")) for l in Path(path).read_text().splitlines())

def prepare(project,evidence):
    project,evidence=Path(project),Path(evidence);project.mkdir(parents=True,exist_ok=True);evidence.mkdir(parents=True,exist_ok=True)
    pins=manifest(B/(NAME+".inputs"))
    assert sorted(pins)==sorted(inputs()),"input list differs"
    for p,h in pins.items():assert T.blob(p)==h,"input changed: "+p
    assert json.loads(Path(FREQ+"receipts.json").read_text())["status"]=="NATIVE_BULK_PSI_PASS"
    # Regenerate the Bernoulli data module used by the accepted batch F001.
    d=project/"_psi"
    subprocess.run([sys.executable,str(F/"generate_bulk_psi.py"),T.SRC,str(d),PI_DATA,"1"],check=True)
    assert T.sha(d/"PsiBer.lean")==manifest(B/"F001.sha256")["PsiBer.lean"],"PsiBer differs from accepted batch"
    shutil.copy(d/"PsiBer.lean",project);shutil.rmtree(d)
    subprocess.run([sys.executable,str(F/"generate_psi_real.py"),T.SRC,str(project),PI_DATA,LOG_DATA],check=True)
    assert (project/"generated.sha256").read_text()==(B/(NAME+".sha256")).read_text(),"generated hashes differ from reviewed manifest"
    out=subprocess.run(["node",str(F/"redteam_psi_real.js"),str(project/"psi-real-results.json")],check=True,capture_output=True,text=True).stdout
    assert json.loads(out)["status"]=="INDEPENDENT_PSI_REAL_PASS"
    (evidence/"redteam-replay.json").write_text(out)
    for m in T.LOCAL+["BulkAtanReceiver","BulkLogReceiver","BulkPsiReceiver","BulkPsiRealReceiver"]:shutil.copy(F/(m+".lean"),project)
    for d,ms in T.GENERATED.items():
        for m in ms:shutil.copy(d+m+".lean",project)
    for x in ("lean-toolchain","lakefile.toml","lake-manifest.json"):shutil.copy(T.TC+x,project);shutil.copy(T.TC+x,evidence)
    for p in [project/"psi-real-results.json",project/"generated.sha256",project/"PsiBerLink.lean",B/(NAME+".inputs"),B/(NAME+"_REDTEAM.md")]+[Path(p) for p in OWN]:
        shutil.copy(p,evidence)
    print("prepared",NAME,len(MODS),"argument modules")

def compile_(project,evidence,shard):
    project,evidence=Path(project),Path(evidence)
    (project/".lake/build/lib/lean").mkdir(parents=True,exist_ok=True)
    def lean(mod):
        start=time.time()
        r=subprocess.run(["timeout","30m","lake","env","lean","-o",f".lake/build/lib/lean/{mod}.olean",mod+".lean"],cwd=project,capture_output=True,text=True)
        return r.returncode,r.stdout+r.stderr,round(time.time()-start,1)
    def record(mod,rc,log,secs,count):
        return dict(T.audit((project/(mod+".lean")).read_text(),log,rc,count),seconds=secs,source_sha256=T.sha(project/(mod+".lean")))
    result={"shard":0,"modules":{}};ok=True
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
        if r["status"]!="PASS":print("exit",rc,"\n"+"\n".join(l for l in log.splitlines() if "error" in l)[:3000],flush=True)
        return mod,r
    with ThreadPoolExecutor(max_workers=3) as pool:
        for mod,r in pool.map(one,MODS):result["modules"][mod]=r
    result["max_child_rss_kb"]=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    (evidence/"shard.json").write_text(json.dumps(result,indent=1)+"\n")

def collect(shards,prepared,out):
    shards,prepared,out=Path(shards),Path(prepared),Path(out);out.mkdir(parents=True,exist_ok=True)
    man=manifest(B/(NAME+".sha256"))
    shutil.copytree(prepared,out,dirs_exist_ok=True);(out/"logs").mkdir(exist_ok=True)
    issues=[];mods={};d=shards
    if not (d/"shard.json").exists():d=shards/"bulk-psireal-shard-0"
    if (d/"shard.json").exists():
        r=json.loads((d/"shard.json").read_text());mods=r["modules"]
        for log in d.glob("*.log"):
            if log.stem in AUDITED or log.stem in MODS:shutil.copy(log,out/"logs"/log.name)
    else:issues.append("no shard result")
    for dep in AUDITED:
        if mods.get(dep,{}).get("status")!="PASS":issues.append(dep+": not passed")
        else:
            want=man[dep+".lean"] if dep in GEN_DEPS else T.sha(F/(dep+".lean"))
            if mods[dep]["source_sha256"]!=want:issues.append(dep+": source differs")
    for m in MODS:
        v=mods.get(m,{})
        if v.get("status")!="PASS":issues.append(m+": not passed")
        elif v["source_sha256"]!=man[m+".lean"]:issues.append(m+": source differs from manifest")
    status="NATIVE_PSI_REAL_PASS" if not issues else "PARTIAL_OR_FAILED"
    (out/"receipts.json").write_text(json.dumps({"status":status,"batch":NAME,"issues":issues,"modules":mods,
        "scope":"Finite expression of psi_pair(x)[0] at x=1/4,1,5/4,3/2, and equality of the listed B_2..B_180 with Mathlib bernoulli. Not proved: that any finite expression approximates digamma or trigamma, the remainder bound, coefficient formulas, tails or positivity."},indent=1)+"\n")
    print(status);print("\n".join(issues[:20]))
    for m,v in mods.items():print(m,v.get("status"),v.get("seconds"))

if __name__=="__main__":
    if sys.argv[1]=="pins":print("".join(f"{T.blob(p)}  {p}\n" for p in inputs()),end="")
    else:{"prepare":prepare,"compile":compile_,"collect":collect}[sys.argv[1]](*sys.argv[2:])
