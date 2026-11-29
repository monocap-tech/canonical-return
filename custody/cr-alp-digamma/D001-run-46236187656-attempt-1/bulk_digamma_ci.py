#!/usr/bin/env python3
"""CI driver for the remainder bound and its application to all values (compact custody).

  prepare PROJECT EVIDENCE          authenticate inputs, regenerate, check hashes
  compile PROJECT EVIDENCE K        compile dependencies and shard K's modules
  collect SHARDS_DIR PREPARED OUT   audit every shard and write compact custody
"""
import json,resource,shutil,subprocess,sys,tempfile,time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import bulk_trig_ci as T
import bulk_psi_ci as P
import bulk_psireal_ci as R

F,B=T.F,T.B
NAME="D001"
SHARDS=5
FCUST="custody/cr-alp-bulk-psi/F001-run-46225228390-attempt-1/"
RCUST="custody/cr-alp-psi-real/R001-run-46230481017-attempt-1/"
NEW=[str(F/x) for x in ("DigammaBound.lean","DigammaLink.lean","generate_digamma.py","bulk_digamma_ci.py")]
ORDER=P.ORDER+["PsiBerLink","BulkPsiRealReceiver","DigammaBound","DigammaLink"]
AUDITED=dict(P.AUDITED,PsiBerLink=7,BulkPsiRealReceiver=3,DigammaBound=4,DigammaLink=4)
REAL=[f"PsiRealA{a}" for a in (1,4,5,6)]
JS=list(range(1,86))
LIMIT="40m"

def inputs():
    return NEW+[str(B/x) for x in ("F001.inputs","F001.sha256","R001.inputs","R001.sha256")]+[
        FCUST+"psi-results.json",FCUST+"receipts.json",RCUST+"psi-real-results.json",RCUST+"receipts.json"]

manifest=P.manifest

def prepare(project,evidence):
    project,evidence=Path(project),Path(evidence);project.mkdir(parents=True,exist_ok=True);evidence.mkdir(parents=True,exist_ok=True)
    pins=manifest(B/(NAME+".inputs"))
    assert sorted(pins)==sorted(inputs()),"input list differs"
    for p,h in pins.items():assert T.blob(p)==h,"input changed: "+p
    assert json.loads(Path(FCUST+"receipts.json").read_text())["status"]=="NATIVE_BULK_PSI_PASS"
    assert json.loads(Path(RCUST+"receipts.json").read_text())["status"]=="NATIVE_PSI_REAL_PASS"
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        P.prepare(project,tmp/"pe");R.prepare(tmp/"rp",tmp/"re")
        for m in REAL+["PsiBerLink","BulkPsiRealReceiver"]:shutil.copy(tmp/"rp"/(m+".lean"),project)
        assert (project/"psi-results.json").read_text()==Path(FCUST+"psi-results.json").read_text()
        assert (tmp/"rp/psi-real-results.json").read_text()==Path(RCUST+"psi-real-results.json").read_text()
        for x in ("lean-toolchain","lakefile.toml","lake-manifest.json"):shutil.copy(T.TC+x,evidence)
    d=project/"_dig"
    subprocess.run([sys.executable,str(F/"generate_digamma.py"),FCUST+"psi-results.json",RCUST+"psi-real-results.json",str(d)],check=True)
    assert (d/"generated.sha256").read_text()==(B/(NAME+".sha256")).read_text(),"generated hashes differ from reviewed manifest"
    shutil.copy(d/"generated.sha256",evidence)
    for p in d.glob("*.lean"):shutil.copy(p,project)
    shutil.rmtree(d)
    for m in ("DigammaBound","DigammaLink"):shutil.copy(F/(m+".lean"),project)
    for p in [B/(NAME+".inputs"),B/(NAME+"_REDTEAM.md")]+[Path(p) for p in NEW]:shutil.copy(p,evidence)
    print("prepared",NAME)

def compile_(project,evidence,shard):
    project,evidence=Path(project),Path(evidence);shard=int(shard);js=JS[shard::SHARDS]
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
    def one(mod,needs=(),count=1):
        if not ok or any(result["modules"].get(n,{}).get("status")!="PASS" for n in needs):
            return mod,{"status":"BLOCKED","issues":["dependency failed"]}
        rc,log,secs=lean(mod)
        (evidence/(mod+".log")).write_text(log[:100000])
        r=record(mod,rc,log,secs,count)
        print(mod,r["status"],secs,flush=True)
        if r["status"]!="PASS":print("exit",rc,"\n"+"\n".join(l for l in log.splitlines() if "error" in l)[:3000],flush=True)
        return mod,r
    def stage(jobs,workers=3):
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for mod,r in pool.map(lambda a:one(*a),jobs):result["modules"][mod]=r
    stage([(f"{k}J{j:03d}",) for j in js for k in ("Atan","Log")])
    stage([(f"PsiJ{j:03d}",(f"AtanJ{j:03d}",f"LogJ{j:03d}")) for j in js])
    stage([(f"DigJ{j:03d}",(f"PsiJ{j:03d}",)) for j in js])
    if shard==0:
        stage([(m,) for m in REAL])
        stage([("DigReal",tuple(REAL),4)])
    result["max_child_rss_kb"]=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    (evidence/"shard.json").write_text(json.dumps(result,indent=1)+"\n")

def collect(shards,prepared,out):
    shards,prepared,out=Path(shards),Path(prepared),Path(out);out.mkdir(parents=True,exist_ok=True)
    man=manifest(B/(NAME+".sha256"))
    accepted={}
    for n in ("A001","L001","F001","R001"):accepted.update(manifest(B/(n+".sha256")))
    for m in AUDITED:
        if m+".lean" not in accepted:accepted[m+".lean"]=T.sha(F/(m+".lean"))
    accepted.update(man)
    shutil.copytree(prepared,out,dirs_exist_ok=True);(out/"logs").mkdir(exist_ok=True)
    mods={};issues=[];info=[]
    for k in range(SHARDS):
        d=shards/f"digamma-shard-{k}"
        if not (d/"shard.json").exists():issues.append(f"shard {k}: no result");continue
        r=json.loads((d/"shard.json").read_text());m=r["modules"]
        want=list(AUDITED)+[f"{x}J{j:03d}" for j in JS[k::SHARDS] for x in ("Atan","Log","Psi","Dig")]
        if k==0:want+=REAL+["DigReal"]
        for mod in want:
            v=m.get(mod,{})
            if v.get("status")!="PASS":issues.append(f"shard {k}: {mod} not passed")
            elif v["source_sha256"]!=accepted[mod+".lean"]:issues.append(f"shard {k}: {mod} source differs")
            if mod not in AUDITED:mods[mod]=v
            if mod.startswith("Dig") and (d/(mod+".log")).exists():
                shutil.copy(d/(mod+".log"),out/"logs"/(f"shard{k}-{mod}.log" if mod in AUDITED else mod+".log"))
        info.append({"shard":k,"max_child_rss_kb":r.get("max_child_rss_kb"),"dependencies":{a:m.get(a) for a in AUDITED}})
    passed=sum(1 for j in JS if mods.get(f"DigJ{j:03d}",{}).get("status")=="PASS")
    real_ok=mods.get("DigReal",{}).get("status")=="PASS"
    status="NATIVE_DIGAMMA_PASS" if not issues and passed==85 and real_ok else "PARTIAL_OR_FAILED"
    (out/"receipts.json").write_text(json.dumps({"status":status,"batch":NAME,"frequencies_passed":passed,"real_arguments_passed":real_ok,
        "issues":issues,"shards":info,"modules":mods,"scope":"The remainder bound 10^-290 for Mathlib Complex.digamma and its derivative at shift 512 with 90 terms; the original 046 psi_pair endpoints enclose digamma(1/4+i nu_j/2) (real and imaginary parts), the real part of its derivative for j=1..85, and digamma(a/4) for a=1,4,5,6. Not proved: the coefficient formulas built from these values, tails, positivity or admission at a=11/10."},indent=1)+"\n")
    print(status,passed,"/ 85 real",real_ok);print("\n".join(issues[:20]))

if __name__=="__main__":
    if sys.argv[1]=="pins":print("".join(f"{T.blob(p)}  {p}\n" for p in inputs()),end="")
    else:{"prepare":prepare,"compile":compile_,"collect":collect}[sys.argv[1]](*sys.argv[2:])
