#!/usr/bin/env python3
"""CI driver for the compact bulk trigonometric table.

  prepare PROJECT EVIDENCE          authenticate inputs, generate, replay, check hashes
  compile PROJECT EVIDENCE K        compile dependencies and shard K's pair modules
  collect SHARDS_DIR PREPARED OUT   audit every shard and write compact custody
"""
import hashlib,json,re,resource,shutil,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
F=Path("formalization/cr-alp");B=F/"bulk"
C1="custody/cr-alp-lean-03b2a-log2-trace/run-46097300574-attempt-1/"
C2="custody/cr-alp-lean-03b2b1-constant-traces/run-46099447047-attempt-1/"
C3="custody/cr-alp-lean-03b2b2a-prime-logs/run-46100522620-attempt-1/"
CP="custody/cr-alp-lean-03b2b2b2b1-negative-pilot/run-46194031155-attempt-1/"
TC="custody/cr-alp-lean-02ar2-matrix-soundness/"
SRC="src/audits/cr_alp_046_full_finite.py"
LOCAL="AnalyticGuards DirectedInterval ElementarySeries TrigSeries DirectedEvaluation RationalTrace GridTrace PrimeLogTrace SignedGridSeries BulkTrigReceiver".split()
GENERATED={C1:["Log2Actual"],C2:["ConstAtan5","ConstAtan239","ConstPi"],C3:["PrimeLog3","PrimeLog5","PrimeLog7","PrimeLog9","PrimeLogs"]}
ORDER="AnalyticGuards DirectedInterval ElementarySeries TrigSeries DirectedEvaluation RationalTrace Log2Actual ConstAtan5 ConstAtan239 ConstPi GridTrace PrimeLogTrace PrimeLog3 PrimeLog5 PrimeLog7 PrimeLog9 PrimeLogs SignedGridSeries BulkTrigReceiver".split()
AUDITED={"SignedGridSeries":8,"BulkTrigReceiver":7}
ALLOWED={"propext","Classical.choice","Quot.sound"}

def inputs():
    files=[str(F/(m+".lean")) for m in LOCAL]+[d+m+".lean" for d,ms in GENERATED.items() for m in ms]
    files+=[TC+x for x in ("lean-toolchain","lakefile.toml","lake-manifest.json")]
    files+=[SRC,C2+"constant-traces.json",C3+"prime-log-traces.json",CP+"receipts.json",
            str(F/"generate_bulk_trig.py"),str(F/"redteam_bulk_trig.js"),str(F/"bulk_trig_ci.py")]
    return files
def blob(p):
    d=Path(p).read_bytes();return hashlib.sha1(b"blob %d\0"%len(d)+d).hexdigest()
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def batch():return json.loads((B/"ACTIVE_BATCH.json").read_text())
def modules_of(cfg):return [f"TrigJ{j:03d}N{n}" for j in range(cfg["jlo"],cfg["jhi"]+1) for n in (2,3,4,5,7,8,9)]
def forbidden(t):return re.search(r"\b(?:sorry|admit|sorryAx|axiom|native_decide)\b",t)

def audit(source,log,rc,count):
    names=re.findall(r"(?m)^#print axioms ([\w.]+)$",source)
    issues=[];found={}
    if len(names)!=count or len(set(names))!=count:issues.append("audit name count")
    if forbidden(source):issues.append("forbidden construct")
    if rc!=0:issues.append("compiler exit %s"%rc)
    if re.search(r"(?m)^\s*(?:error:|.*: error:)",log):issues.append("compiler error")
    for name in names:
        hits=list(re.finditer(r"^'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",log,re.M))
        if len(hits)!=1:issues.append(name+": missing or duplicate audit");continue
        ax={a.strip() for a in (hits[0].group(1) or "").split(",") if a.strip()}
        if ax<=ALLOWED:found[name]=sorted(ax)
        else:issues.append(name+": forbidden axiom "+str(sorted(ax-ALLOWED)))
    return {"status":"PASS" if not issues and len(found)==count else "FAIL","expected":count,"declarations":found,"issues":issues}

def prepare(project,evidence):
    project,evidence=Path(project),Path(evidence);project.mkdir(parents=True,exist_ok=True);evidence.mkdir(parents=True,exist_ok=True)
    cfg=batch();name=cfg["batch"]
    pins=dict(reversed(l.split("  ")) for l in (B/(name+".inputs")).read_text().splitlines())
    assert sorted(pins)==sorted(inputs()),"input list differs"
    for p,h in pins.items():assert blob(p)==h,"input changed: "+p
    prev=json.loads(Path(CP+"receipts.json").read_text())
    assert prev["status"]=="NATIVE_SIGNED_NEG_PILOT_PASS"
    gen=[sys.executable,str(F/"generate_bulk_trig.py"),SRC,str(project),C2+"constant-traces.json",C3+"prime-log-traces.json",str(cfg["jlo"]),str(cfg["jhi"])]
    subprocess.run(gen,check=True)
    assert (project/"generated.sha256").read_text()==(B/(name+".sha256")).read_text(),"generated hashes differ from reviewed manifest"
    out=subprocess.run(["node",str(F/"redteam_bulk_trig.js"),C2+"constant-traces.json",C3+"prime-log-traces.json",str(project/"batch-results.json"),str(cfg["jlo"]),str(cfg["jhi"])],check=True,capture_output=True,text=True).stdout
    assert json.loads(out)["status"]=="INDEPENDENT_BULK_TRIG_PASS"
    (evidence/"redteam-replay.json").write_text(out)
    for m in LOCAL:shutil.copy(F/(m+".lean"),project)
    for d,ms in GENERATED.items():
        for m in ms:shutil.copy(d+m+".lean",project)
    for x in ("lean-toolchain","lakefile.toml","lake-manifest.json"):shutil.copy(TC+x,project);shutil.copy(TC+x,evidence)
    for p in (project/"batch-results.json",project/"generated.sha256",B/"ACTIVE_BATCH.json",B/(name+".inputs"),B/(name+"_REDTEAM.md"),
              F/"generate_bulk_trig.py",F/"redteam_bulk_trig.js",F/"bulk_trig_ci.py",F/"BulkTrigReceiver.lean"):
        shutil.copy(p,evidence)
    print("prepared",name,len(modules_of(cfg)),"pair modules")

def compile_(project,evidence,shard):
    project,evidence=Path(project),Path(evidence);shard=int(shard);cfg=batch()
    mine=modules_of(cfg)[shard::cfg["shards"]]
    lib=project/".lake/build/lib/lean";lib.mkdir(parents=True,exist_ok=True)
    def lean(mod,limit):
        start=time.time()
        r=subprocess.run(["timeout",limit,"lake","env","lean","-o",f".lake/build/lib/lean/{mod}.olean",mod+".lean"],cwd=project,capture_output=True,text=True)
        return r.returncode,r.stdout+r.stderr,round(time.time()-start,1)
    result={"shard":shard,"modules":{}}
    ok=True
    for mod in ORDER:
        rc,log,secs=lean(mod,"15m")
        (evidence/(mod+".log")).write_text(log[-200000:])
        if mod in AUDITED:result["modules"][mod]=dict(audit((project/(mod+".lean")).read_text(),log,rc,AUDITED[mod]),seconds=secs,source_sha256=sha(project/(mod+".lean")))
        print(mod,rc,secs,flush=True)
        if rc!=0 or (mod in AUDITED and result["modules"][mod]["status"]!="PASS"):
            print(log[:6000]);ok=False;break
    def one(mod):
        if not ok:return mod,{"status":"BLOCKED","issues":["dependency failed"]}
        rc,log,secs=lean(mod,"15m")
        (evidence/(mod+".log")).write_text(log[:100000])
        r=dict(audit((project/(mod+".lean")).read_text(),log,rc,2),seconds=secs,source_sha256=sha(project/(mod+".lean")))
        print(mod,r["status"],secs,flush=True)
        if r["status"]!="PASS":print("\n".join(l for l in log.splitlines() if "error" in l)[:3000],flush=True)
        return mod,r
    with ThreadPoolExecutor(max_workers=3) as pool:
        for mod,r in pool.map(one,mine):result["modules"][mod]=r
    result["max_child_rss_kb"]=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    (evidence/"shard.json").write_text(json.dumps(result,indent=1)+"\n")

def collect(shards,prepared,out):
    shards,prepared,out=Path(shards),Path(prepared),Path(out);out.mkdir(parents=True,exist_ok=True)
    cfg=batch();mods=modules_of(cfg)
    manifest=dict(reversed(l.split("  ")) for l in (B/(cfg["batch"]+".sha256")).read_text().splitlines())
    shutil.copytree(prepared,out,dirs_exist_ok=True)
    pairs={};issues=[];shard_info=[]
    for k in range(cfg["shards"]):
        d=next(iter(sorted(shards.glob(f"*shard-{k}"))),None)
        if d is None or not (d/"shard.json").exists():issues.append(f"shard {k}: no result");continue
        r=json.loads((d/"shard.json").read_text());m=r["modules"]
        for dep in AUDITED:
            if m.get(dep,{}).get("status")!="PASS":issues.append(f"shard {k}: {dep} not passed")
            elif m[dep]["source_sha256"]!=sha(F/(dep+".lean")):issues.append(f"shard {k}: {dep} source differs")
        for mod in mods[k::cfg["shards"]]:
            v=m.get(mod)
            if v is None:issues.append(mod+": missing");continue
            if v.get("status")=="PASS" and v["source_sha256"]!=manifest[mod+".lean"]:issues.append(mod+": source differs from manifest")
            pairs[mod]=v
        shard_info.append({"shard":k,"max_child_rss_kb":r.get("max_child_rss_kb"),"dependencies":{a:m.get(a) for a in AUDITED}})
        (out/"logs").mkdir(exist_ok=True)
        for log in d.glob("*.log"):
            if log.stem.startswith("TrigJ") or log.stem in AUDITED:
                shutil.copy(log,out/"logs"/(log.name if log.stem.startswith("TrigJ") else f"shard{k}-{log.name}"))
    passed=sorted(m for m,v in pairs.items() if v.get("status")=="PASS")
    for m in mods:
        if m not in passed:issues.append(m+": not passed")
    status="NATIVE_BULK_TRIG_BATCH_PASS" if not issues and len(passed)==len(mods) else "PARTIAL_OR_FAILED"
    (out/"receipts.json").write_text(json.dumps({"status":status,"batch":cfg,"pairs_expected":len(mods),"pairs_passed":len(passed),
        "issues":issues,"shards":shard_info,"pairs":pairs,"scope":"Original 046 sine/cosine table entries for the listed j and all seven n only; no single aggregate theorem, coefficient formula, Gamma or tail claim."},indent=1)+"\n")
    print(status,len(passed),"/",len(mods));print("\n".join(issues[:20]))

if __name__=="__main__":
    {"prepare":prepare,"compile":compile_,"collect":collect}[sys.argv[1]](*sys.argv[2:]) if sys.argv[1]!="pins" else print("".join(f"{blob(p)}  {p}\n" for p in inputs()),end="")
