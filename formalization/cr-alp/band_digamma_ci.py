#!/usr/bin/env python3
"""CI driver for the CR-ALP-049 band digamma values (modes 86..205), compact custody.

For each band mode j the shard compiles AtanJ, LogJ (inputs of the finite Euler-Maclaurin
expression), PsiJ (the expression, as in batch F001) and DigJ (the proved 10^-290 remainder
bound applied, as in batch D001). Receivers and arithmetic are those accepted for j = 1..85;
the modules come from generate_band.py, which runs the accepted generators with only their
frequency range changed.

  prepare PROJECT EVIDENCE          authenticate inputs, generate, replay, check hashes
  compile PROJECT EVIDENCE K        compile dependencies and shard K's modules
  collect SHARDS_DIR PREPARED OUT   audit every shard and write compact custody
"""
import json,resource,shutil,subprocess,sys,tempfile,time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import bulk_trig_ci as T
import bulk_psi_ci as P
import bulk_psireal_ci as R
import bulk_digamma_ci as D

F,B=T.F,T.B
NAME="D002"
JS=list(range(86,206))
SHARDS=24
ORDER=D.ORDER
AUDITED=D.AUDITED
KINDS=("Atan","Log","Psi","Dig")
LIMIT="40m"
OWN=[str(F/x) for x in ("generate_band.py","band_digamma_ci.py")]

def inputs():
    s=set(P.inputs())|set(R.inputs())|set(D.inputs())|set(OWN)
    return sorted(s)

manifest=P.manifest

def generate(work):
    """Run the four band generators into work/<kind>; return {kind/file: sha256}."""
    work=Path(work);src=T.SRC
    runs=[("atan",[src,work/"atan",P.PI_DATA,P.PILOT_DATA]),("log",[src,work/"log",P.PI_DATA,P.LOG_DATA]),
          ("psi",[src,work/"psi",P.PI_DATA]+[str(j) for j in JS])]
    for kind,args in runs:subprocess.run([sys.executable,str(F/"generate_band.py"),kind]+[str(a) for a in args],check=True,stdout=sys.stderr)
    subprocess.run([sys.executable,str(F/"generate_band.py"),"digamma",str(work/"psi/psi-results.json"),D.RCUST+"psi-real-results.json",str(work/"dig")],check=True,stdout=sys.stderr)
    out={}
    for kind in ("atan","log","psi","dig"):
        for k,v in manifest(work/kind/"generated.sha256").items():out[kind+"/"+k]=v
    return out

def prepare(project,evidence):
    project,evidence=Path(project),Path(evidence);project.mkdir(parents=True,exist_ok=True);evidence.mkdir(parents=True,exist_ok=True)
    pins=manifest(B/(NAME+".inputs"))
    assert sorted(pins)==sorted(inputs()),"input list differs"
    for p,h in pins.items():assert T.blob(p)==h,"input changed: "+p
    for c,st in ((P.AT,"NATIVE_BULK_ATAN_PASS"),(P.LOGC,"NATIVE_BULK_LOG_PASS"),(D.FCUST,"NATIVE_BULK_PSI_PASS"),(D.RCUST,"NATIVE_PSI_REAL_PASS")):
        assert json.loads(Path(c+"receipts.json").read_text())["status"]==st,c
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        R.prepare(tmp/"rp",tmp/"re")
        shutil.copy(tmp/"rp"/"PsiBerLink.lean",project)
        hashes=generate(tmp/"g")
        want="".join(f"{hashes[k]}  {k}\n" for k in sorted(hashes))
        assert want==(B/(NAME+".sha256")).read_text(),"generated hashes differ from reviewed manifest"
        assert hashes["psi/PsiBer.lean"]==manifest(B/"F001.sha256")["PsiBer.lean"],"PsiBer differs from accepted batch"
        out=subprocess.run(["node",str(F/"redteam_bulk_psi.js"),P.PI_DATA,str(tmp/"g/psi/psi-results.json")],check=True,capture_output=True,text=True).stdout
        assert json.loads(out)["status"]=="INDEPENDENT_BULK_PSI_PASS"
        (evidence/"redteam-replay.json").write_text(out)
        for kind,prefix in (("atan","Atan"),("log","Log"),("psi","Psi"),("dig","Dig")):
            for j in JS:shutil.copy(tmp/"g"/kind/f"{prefix}J{j:03d}.lean",project)
        shutil.copy(tmp/"g/psi/PsiBer.lean",project)
        for x in ("atan/atan-results.json","log/log-results.json","psi/psi-results.json"):shutil.copy(tmp/"g"/x,evidence)
    for m in T.LOCAL+["BulkAtanReceiver","BulkLogReceiver","BulkPsiReceiver","BulkPsiRealReceiver","DigammaBound","DigammaLink"]:shutil.copy(F/(m+".lean"),project)
    for d,ms in T.GENERATED.items():
        for m in ms:shutil.copy(d+m+".lean",project)
    for x in ("lean-toolchain","lakefile.toml","lake-manifest.json"):shutil.copy(T.TC+x,project);shutil.copy(T.TC+x,evidence)
    for p in [B/(NAME+".inputs"),B/(NAME+".sha256"),B/(NAME+"_REDTEAM.md")]+[Path(p) for p in OWN]:shutil.copy(p,evidence)
    print("prepared",NAME,len(JS),"band frequencies")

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
    def one(mod,needs=()):
        if not ok or any(result["modules"].get(n,{}).get("status")!="PASS" for n in needs):
            return mod,{"status":"BLOCKED","issues":["dependency failed"]}
        rc,log,secs=lean(mod)
        (evidence/(mod+".log")).write_text(log[:100000])
        r=record(mod,rc,log,secs,1)
        print(mod,r["status"],secs,flush=True)
        if r["status"]!="PASS":print("exit",rc,"\n"+"\n".join(l for l in log.splitlines() if "error" in l)[:3000],flush=True)
        return mod,r
    def stage(jobs):
        with ThreadPoolExecutor(max_workers=3) as pool:
            for mod,r in pool.map(lambda a:one(*a),jobs):result["modules"][mod]=r
    stage([(f"{k}J{j:03d}",) for j in js for k in ("Atan","Log")])
    stage([(f"PsiJ{j:03d}",(f"AtanJ{j:03d}",f"LogJ{j:03d}")) for j in js])
    stage([(f"DigJ{j:03d}",(f"PsiJ{j:03d}",)) for j in js])
    result["max_child_rss_kb"]=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    (evidence/"shard.json").write_text(json.dumps(result,indent=1)+"\n")

def collect(shards,prepared,out):
    shards,prepared,out=Path(shards),Path(prepared),Path(out);out.mkdir(parents=True,exist_ok=True)
    man={k.split("/",1)[1]:v for k,v in manifest(B/(NAME+".sha256")).items()}
    accepted=dict(man)
    for n in ("A001","L001","F001","R001","D001"):
        for k,v in manifest(B/(n+".sha256")).items():accepted.setdefault(k,v)
    for m in AUDITED:
        if m+".lean" not in accepted:accepted[m+".lean"]=T.sha(F/(m+".lean"))
    shutil.copytree(prepared,out,dirs_exist_ok=True);(out/"logs").mkdir(exist_ok=True)
    mods={};issues=[];info=[]
    for k in range(SHARDS):
        d=shards/f"band-digamma-shard-{k}"
        if not (d/"shard.json").exists():issues.append(f"shard {k}: no result");continue
        r=json.loads((d/"shard.json").read_text());m=r["modules"]
        want=list(AUDITED)+[f"{x}J{j:03d}" for j in JS[k::SHARDS] for x in KINDS]
        for mod in want:
            v=m.get(mod,{})
            if v.get("status")!="PASS":issues.append(f"shard {k}: {mod} not passed")
            elif v["source_sha256"]!=(man if mod not in AUDITED else accepted)[mod+".lean"]:issues.append(f"shard {k}: {mod} source differs")
            if mod not in AUDITED:mods[mod]=v
            if (mod.startswith("Dig") or mod in AUDITED) and (d/(mod+".log")).exists():
                shutil.copy(d/(mod+".log"),out/"logs"/(f"shard{k}-{mod}.log" if mod in AUDITED else mod+".log"))
        info.append({"shard":k,"max_child_rss_kb":r.get("max_child_rss_kb"),"dependencies":{a:m.get(a) for a in AUDITED}})
    passed=sum(1 for j in JS if mods.get(f"DigJ{j:03d}",{}).get("status")=="PASS")
    status="NATIVE_BAND_DIGAMMA_PASS" if not issues and passed==len(JS) else "PARTIAL_OR_FAILED"
    (out/"receipts.json").write_text(json.dumps({"status":status,"batch":NAME,"js":[JS[0],JS[-1]],"frequencies_passed":passed,
        "issues":issues,"shards":info,"modules":mods,"scope":"For the CR-ALP-049 band modes j=86..205: the original 046 psi_pair endpoints (046 arithmetic, shift 512, 90 terms, widened by 10^50 raw units) enclose Re and Im of Mathlib Complex.digamma(1/4+i nu_j/2) and the real part of its derivative. Not proved: the band coefficient formulas, the fit, residual, tails, positivity or admission at a=11/10."},indent=1)+"\n")
    print(status,passed,"/",len(JS));print("\n".join(issues[:20]))

if __name__=="__main__":
    if sys.argv[1]=="pins":print("".join(f"{T.blob(p)}  {p}\n" for p in inputs()),end="")
    elif sys.argv[1]=="manifest":
        with tempfile.TemporaryDirectory() as tmp:h=generate(tmp);print("".join(f"{h[k]}  {k}\n" for k in sorted(h)),end="")
    else:{"prepare":prepare,"compile":compile_,"collect":collect}[sys.argv[1]](*sys.argv[2:])
