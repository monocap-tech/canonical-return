#!/usr/bin/env python3
"""Close the Short.Frame import gate for the native-checks modules.

  native_short_import_ci.py WL OUT [CHAINS]   (run from the canonical-return root)

WL is the weil-lab checkout prepared exactly as in cr-alp-tail-wire.yml
(T032, run 46350052150): ref 5a9e4d5752d7a16b60380d68a5901e7b3c01f719, RETURN
closure assembled at f2e8ec89ae4bf8687a652b299b730d6d1baa43f7, and the modules
WeilDefect.MasterReturn.LogCarrierBoundedAnalysis and
WeilDefect.Arithmetic.ActualZetaArchimedeanCoordinates built with lake.

Step 1 recompiles the 25-module Short/Checks closure in the T032 order and
checks each source hash against the T032 receipt. Step 2 compiles the
native-checks modules that import Short, with the same named axiom audit
(only propext, Classical.choice, Quot.sound; no sorry/admit/axiom/native_decide).
No module is replaced by a placeholder; any failure stops the run.

CHAINS holds the artifacts of the chain jobs of the same workflow. CHAINS/digamma has,
for each shard K, digamma-shard-K (the audit record written by bulk_digamma_ci.py compile)
and digamma-oleans-K (its compiled modules); CHAINS/trig-B001 and CHAINS/trig-B002 hold
the same for the accepted sine/cosine batches (bulk_trig_ci.py, through
native_trig_chain.py). Before PrimeBoxes is compiled, both trig batches are prepared and
audited the same way (status NATIVE_BULK_TRIG_BATCH_PASS) and PrimeBoxes.lean must equal
the output of generate_prime_boxes.py. Before DigammaBoxes is compiled, the D001
inputs are regenerated and checked by bulk_digamma_ci.py prepare, every shard is audited
by bulk_digamma_ci.py collect (status must be NATIVE_DIGAMMA_PASS), and DigammaBoxes.lean
must equal the output of generate_digamma_boxes.py. Modules of this run take precedence
over the shard modules on the search path.
"""
import hashlib,json,os,re,shutil,subprocess,sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import bulk_trig_ci as T
import tempfile

F=T.F
T032="custody/cr-alp-tail-wire/T032-run-46350052150-attempt-1/receipts.json"
CLOSURE={"Receiver":6,"Assembly":11,"ReturnBridge":7,"Attachment":10,"DigammaBound":4,"CoefficientSeries":7,"GammaSine":5,"BoundaryBound":4,"PrimeNorm":3,"Comparator":4,"TailCore":3,"TailWire":4,"Short":8,"Reduce":5,"Entries":14,"GammaEntries":5,"PoleGamma":7,"Assemble":8,"Represent":10,"FarCoeff":5,"FarSeries":7,"FarOsc":3,"FarPole":7,"FarMatrix":3,"Checks":4}
C2="custody/cr-alp-lean-03b2b1-constant-traces/run-46099447047-attempt-1/"
LP="custody/cr-alp-lean-03b2b2b1-log-pi/run-46104602405-attempt-1/"
C3="custody/cr-alp-lean-03b2b2a-prime-logs/run-46100522620-attempt-1/"
GEN={"ConstAtan5":C2,"ConstAtan239":C2,"ConstPi":C2,"Log2Actual":LP,"LogPiActual":LP,
     "PrimeLog3":C3,"PrimeLog5":C3,"PrimeLog7":C3,"PrimeLog9":C3,"PrimeLogs":C3}
NATIVE={"NativePivotCoordinate":3,"NativeCoordinateBridge":2,"NativePhysicalPivot":1,"NativePivotBasis":6,"NativeRowAttachment":16,"NativeFormAttachment":5,"AnalyticGuards":25,"DirectedInterval":14,"ElementarySeries":15,"TrigSeries":6,"DirectedEvaluation":14,"RationalTrace":7,"GridTrace":14,"ResolventEnclosure":8,"ConstAtan5":4,"ConstAtan239":4,"ConstPi":3,"FrequencyBoxes":6,"Log2Actual":4,"LogPiActual":16,
        "PrimeLogTrace":3,"PrimeLog3":4,"PrimeLog5":4,"PrimeLog7":4,"PrimeLog9":4,"PrimeLogs":21,
        "DigammaBoxes":262,"PrimeBoxes":203,"PoleBoxes":377,"PoleConst":93,"PoleSeries":195,"EntryBoxes":262,"EntryPairs":1765,"C49Prims":12,"Congruence049H":10,"Congruence049":16,
        "BandPrimeBoxes":240,"BandDigammaBoxes":240,"BandPoleBoxes":240,"BandPoleSeries":240,"BandEntryBoxes":240,
        "B49Lit":23,"B49Data":4,"B49ChkRT":2,"B49ChkRF":2,"B49ChkLT":1,"B49ChkLF":1,"B49ChkUT":1,"B49ChkUF":1,"B49ChkXT":1,"B49ChkXF":1,"B49ChkTT0":11,"B49ChkTT1":11,"B49ChkTT2":11,"B49ChkTT3":10,"B49ChkTF0":11,"B49ChkTF1":11,"B49ChkTF2":11,"B49ChkTF3":9,"B49ChkWT0":11,"B49ChkWT1":11,"B49ChkWT2":11,"B49ChkWT3":10,"B49ChkWF0":11,"B49ChkWF1":11,"B49ChkWF2":11,"B49ChkWF3":9,"B49ChkQT0":11,"B49ChkQT1":11,"B49ChkQT2":11,"B49ChkQT3":10,"B49ChkQF0":11,"B49ChkQF1":11,"B49ChkQF2":11,"B49ChkQF3":9,"B49ChkCT0":22,"B49ChkCT1":22,"B49ChkCT2":22,"B49ChkCT3":20,"B49ChkCF0":22,"B49ChkCF1":22,"B49ChkCF2":22,"B49ChkCF3":18,"B49SubTT":1,"B49SubTF":1,"B49SubWT":1,"B49SubWF":1,"B49SubQT":1,"B49SubQF":1,"B49SubCT":2,"B49SubCF":2,"B49Proofs":53,"TailLemmas":5,"TailPrime":3}

wl,out=Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=True);(out/"logs").mkdir(exist_ok=True)
work=wl/"cralp";work.mkdir(exist_ok=True)
chains=Path(sys.argv[3]).resolve() if len(sys.argv)>3 else None
dig=chains/"digamma" if chains else None
digolean=wl/"digolean"

def stage(dirs):
    # Modules this run compiles itself are not staged; every one of them that a chain module
    # imports must therefore come before the first CHAIN module in NATIVE.
    own=set(CLOSURE)|set(NATIVE)
    digolean.mkdir(exist_ok=True);n=0
    for d in dirs:
        for f in d.glob("*.olean"):
            if f.stem not in own:shutil.copy(f,digolean);n+=1
    print("staged",n,"chain module files",flush=True)

def generated_equal(gen,mod):
    with tempfile.TemporaryDirectory() as tmp:
        g=Path(tmp)/(mod+".lean")
        subprocess.run([sys.executable,str(F/gen),str(g)],check=True)
        return g.read_text()==(F/(mod+".lean")).read_text()

def trig_chain():
    """Authenticate and audit both accepted trig batches; stage their modules. Returns issues."""
    import native_trig_chain as NT
    issues=[];dirs=[]
    for b in ("B001","B002"):
        cfg=NT.config(b);T.batch=lambda cfg=cfg:cfg
        with tempfile.TemporaryDirectory() as tmp:
            tmp=Path(tmp);sh=chains/("trig-"+b)
            T.prepare(tmp/"p",tmp/"e");T.collect(sh,tmp/"e",tmp/"c")
            r=json.loads((tmp/"c"/"receipts.json").read_text())
            shutil.copy(tmp/"c"/"receipts.json",out/("trig-"+b+"-receipts.json"))
            if r["status"]!="NATIVE_BULK_TRIG_BATCH_PASS":issues+=["trig "+b+": "+r["status"]]+r["issues"][:10]
        dirs+=sorted(sh.glob("trig-"+b+"-oleans-*"))
    if issues:return issues
    stage(dirs)
    if not generated_equal("generate_prime_boxes.py","PrimeBoxes"):return ["PrimeBoxes.lean differs from generate_prime_boxes.py output"]
    return []

def digamma_chain():
    """Authenticate and audit the digamma shards; stage their modules. Returns issues."""
    import bulk_digamma_ci as Dg
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        Dg.prepare(tmp/"p",tmp/"e");Dg.collect(dig,tmp/"e",tmp/"c")
        r=json.loads((tmp/"c"/"receipts.json").read_text())
        shutil.copy(tmp/"c"/"receipts.json",out/"digamma-receipts.json")
        if r["status"]!="NATIVE_DIGAMMA_PASS":return ["digamma chain: "+r["status"]]+r["issues"][:10]
    stage(sorted(dig.glob("digamma-oleans-*")))
    if not generated_equal("generate_digamma_boxes.py","DigammaBoxes"):return ["DigammaBoxes.lean differs from generate_digamma_boxes.py output"]
    return []

def pole_boxes():
    """PoleBoxes imports PrimeBoxes, whose chain modules trig_chain has already staged."""
    if not (digolean/"TrigJ001N2.olean").exists():return ["trig chain not staged"]
    if not generated_equal("generate_pole_boxes.py","PoleBoxes"):return ["PoleBoxes.lean differs from generate_pole_boxes.py output"]
    return []

def pole_series():
    """PoleConst and PoleSeries import PoleBoxes and DigammaBoxes; both chains are staged."""
    if not (digolean/"TrigJ001N2.olean").exists() or not (digolean/"DigJ001.olean").exists():
        return ["chains not staged"]
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([sys.executable,str(F/"generate_pole_series.py"),tmp],check=True)
        for m in ("PoleConst","PoleSeries"):
            if (Path(tmp)/(m+".lean")).read_text()!=(F/(m+".lean")).read_text():
                return [m+".lean differs from generate_pole_series.py output"]
    return []

def entry_boxes():
    """EntryBoxes and EntryPairs import the pole and digamma boxes; both chains are staged."""
    if not (digolean/"TrigJ001N2.olean").exists() or not (digolean/"DigJ001.olean").exists():
        return ["chains not staged"]
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([sys.executable,str(F/"generate_entry_boxes.py"),tmp],check=True)
        for m in ("EntryBoxes","EntryPairs"):
            if (Path(tmp)/(m+".lean")).read_text()!=(F/(m+".lean")).read_text():
                return [m+".lean differs from generate_entry_boxes.py output"]
    return []

def congruence049():
    """Congruence049H and Congruence049 are generated from 046's bank (rebuilt and hashed by the
    generator) and 049's V; both chains are staged."""
    if not (digolean/"TrigJ001N2.olean").exists() or not (digolean/"DigJ001.olean").exists():
        return ["chains not staged"]
    with tempfile.TemporaryDirectory() as tmp:
        r=subprocess.run([sys.executable,"-I",str(F/"generate_congruence049.py"),tmp],capture_output=True,text=True)
        if r.returncode:return ["generate_congruence049.py failed: "+r.stderr[-400:]]
        print(r.stderr.strip(),flush=True)
        for m in ("C49Prims","Congruence049H","Congruence049"):
            if (Path(tmp)/(m+".lean")).read_text()!=(F/(m+".lean")).read_text():
                return [m+".lean differs from generate_congruence049.py output"]
    return []

BAND_TRIG="custody/cr-alp-band-trig/B003-run-52126658435-attempt-1/"
BAND_DIG="custody/cr-alp-band-digamma/D002-run-52162917331-attempt-1/"

def band_trig_chain():
    """Authenticate and audit band batch B003 (band_trig_ci.py); stage its modules."""
    import band_trig_ci as BT
    rec=json.loads(Path(BAND_TRIG+"receipts.json").read_text())
    if rec["status"]!="NATIVE_BULK_TRIG_BATCH_PASS" or rec["batch"]!=BT.batch():return ["B003 custody receipt: "+rec["status"]]
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp);sh=chains/"band-trig"
        BT.prepare(tmp/"p",tmp/"e");BT.collect(sh,tmp/"e",tmp/"c")
        r=json.loads((tmp/"c"/"receipts.json").read_text())
        shutil.copy(tmp/"c"/"receipts.json",out/"band-trig-receipts.json")
        if r["status"]!="NATIVE_BULK_TRIG_BATCH_PASS":return ["band trig: "+r["status"]]+r["issues"][:10]
    stage(sorted((chains/"band-trig").glob("band-trig-oleans-*")))
    return []

def band_digamma_chain():
    """Authenticate and audit band batch D002 (band_digamma_ci.py); stage its modules."""
    import band_digamma_ci as BD
    rec=json.loads(Path(BAND_DIG+"receipts.json").read_text())
    if rec["status"]!="NATIVE_BAND_DIGAMMA_PASS":return ["D002 custody receipt: "+rec["status"]]
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp);sh=chains/"band-digamma"
        BD.prepare(tmp/"p",tmp/"e");BD.collect(sh,tmp/"e",tmp/"c")
        r=json.loads((tmp/"c"/"receipts.json").read_text())
        shutil.copy(tmp/"c"/"receipts.json",out/"band-digamma-receipts.json")
        if r["status"]!="NATIVE_BAND_DIGAMMA_PASS":return ["band digamma: "+r["status"]]+r["issues"][:10]
    stage(sorted((chains/"band-digamma").glob("band-digamma-oleans-*")))
    return []

BAND=("BandPrimeBoxes","BandDigammaBoxes","BandPoleBoxes","BandPoleSeries","BandEntryBoxes")
def band_boxes():
    """The band box modules must equal generate_band_boxes.py output; both band chains are staged."""
    if not (digolean/"TrigJ086N2.olean").exists() or not (digolean/"DigJ086.olean").exists():
        return ["band chains not staged"]
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([sys.executable,str(F/"generate_band_boxes.py"),tmp],check=True)
        for m in BAND:
            if (Path(tmp)/(m+".lean")).read_text()!=(F/(m+".lean")).read_text():
                return [m+".lean differs from generate_band_boxes.py output"]
    return []

def band_prime():return band_trig_chain() or band_boxes_if_staged()
def band_dig():return band_digamma_chain() or band_boxes()
def band_boxes_if_staged():
    """BandPrimeBoxes needs only the band trig chain; the full check runs at BandDigammaBoxes."""
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([sys.executable,str(F/"generate_band_boxes.py"),tmp],check=True)
        if (Path(tmp)/"BandPrimeBoxes.lean").read_text()!=(F/"BandPrimeBoxes.lean").read_text():
            return ["BandPrimeBoxes.lean differs from generate_band_boxes.py output"]
    return []

FIT049=("B49Lit","B49Data")+tuple("B49Chk"+c+T for c in "RLUX" for T in "TF")+tuple(f"B49Chk{c}{T}{k}" for c in "TWQC" for T in "TF" for k in range(4))+tuple("B49Sub"+c+T for c in "TWQC" for T in "TF")+("B49Proofs",)
_fit049=[]
def fit049():
    """B49Lit, B49Data, B49Proofs must equal generate_fit049.py output (which also checks the
    margin certificate in Python); both band chains are staged."""
    if not (digolean/"TrigJ086N2.olean").exists() or not (digolean/"DigJ086.olean").exists():
        return ["band chains not staged"]
    if _fit049:return _fit049[0]
    with tempfile.TemporaryDirectory() as tmp:
        r=subprocess.run([sys.executable,"-I",str(F/"generate_fit049.py"),tmp],capture_output=True,text=True)
        if r.returncode:_fit049.append(["generate_fit049.py failed: "+r.stderr[-400:]]);return _fit049[0]
        print(r.stdout.strip(),flush=True)
        issues=[m+".lean differs from generate_fit049.py output" for m in FIT049
                if (Path(tmp)/(m+".lean")).read_text()!=(F/(m+".lean")).read_text()]
    _fit049.append(issues);return issues

CHAIN={**{m:fit049 for m in FIT049},"BandPrimeBoxes":band_prime,"BandDigammaBoxes":band_dig,"BandPoleBoxes":band_boxes,"BandPoleSeries":band_boxes,"BandEntryBoxes":band_boxes,
       "DigammaBoxes":digamma_chain,"PrimeBoxes":trig_chain,"PoleBoxes":pole_boxes,
       "PoleConst":pole_series,"PoleSeries":pole_series,"EntryBoxes":entry_boxes,"EntryPairs":entry_boxes,
       "Congruence049H":congruence049,"Congruence049":congruence049,"C49Prims":congruence049}

pinned=json.loads(Path(T032).read_text())
assert pinned["status"]=="NATIVE_TAIL_WIRE_PASS"
assert list(pinned["modules"])==list(CLOSURE),"closure order differs from T032"
# Module cache (NATIVE_CACHE): a module that passed in an earlier run of this workflow is reused,
# with its compiled file and its compiler log, when its source and the sources of every module
# before it (and the toolchain and chain manifests) are unchanged. Its audit is rerun on that log.
cache=Path(os.environ["NATIVE_CACHE"]) if os.environ.get("NATIVE_CACHE") else None
key=hashlib.sha256(b"".join([(wl/"lean-toolchain").read_bytes(),(wl/"lake-manifest.json").read_bytes(),
    subprocess.run(["git","rev-parse","HEAD"],cwd=wl,capture_output=True).stdout]
    +[p.name.encode()+p.read_bytes() for p in sorted((F/"bulk").glob("*.inputs"))+sorted((F/"bulk").glob("*.sha256"))])).hexdigest()
used=set()
# Time budget: a module is started only with at least 5 minutes left, and its compile is cut at
# the budget, so the job always ends in time to save the module cache for the next run.
T0=time.time();BUDGET=float(os.environ.get("NATIVE_BUDGET_MIN","320"))*60
# The B49Chk modules import only B49Data and not each other: they compile side by side.
PAR=[m for m in NATIVE if m.startswith("B49Chk")]
# NATIVE_PARTS splits the large check parts across jobs: "none" defers every part that is not
# cached yet, a comma list compiles only those parts. A deferred part stops the run before
# the modules that import it, with status NATIVE_SHORT_IMPORT_DEFERRED.
PARTS=os.environ.get("NATIVE_PARTS")
def deferred(m):
    if PARTS is None or not re.fullmatch(r"B49Chk[TWQC][TF]\d",m):return False
    return m not in [x for x in PARTS.split(",") if x]
created=set();any_deferred=False
# Hand-written modules that import chain modules (and so need the chain's olean path).
AFTER_CHAIN=("TailLemmas","TailPrime")
from concurrent.futures import ThreadPoolExecutor
pool=ThreadPoolExecutor(max_workers=int(os.environ.get("NATIVE_PAR","3")));futures={}
def source(mod):
    if mod in GEN:return Path(GEN[mod])/(mod+".lean")
    return F/(mod+".lean")
keys={};k0=key
for mod,count in list(CLOSURE.items())+list(NATIVE.items()):
    k0=hashlib.sha256(f"{k0} {mod} {T.sha(source(mod))} {count}".encode()).hexdigest();keys[mod]=k0
def compile_(mod,tmo=None):
    # The timeout is taken when the compile starts, not when it is queued, so a queued module
    # never runs past the time budget.
    rem=BUDGET-(time.time()-T0)
    if rem<300:return None,"time budget spent before this module started",0
    if tmo is None:tmo=timeout_for(mod,rem)
    start=time.time();extra=f":{digolean}" if mod in CHAIN or mod in AFTER_CHAIN else ""
    cmd=f'LEAN_PATH="{work}{extra}:$LEAN_PATH" timeout {tmo} lean -R cralp -o cralp/{mod}.olean cralp/{mod}.lean'
    r=subprocess.run(["lake","env","bash","-c",cmd],cwd=wl,capture_output=True,text=True)
    return r.returncode,r.stdout+r.stderr,round(time.time()-start,1)
def build_side(mod):
    # A module compiled side by side goes into the module cache as soon as it passes, so a
    # run that ends early still keeps it.
    rc,log,secs=compile_(mod)
    if rc is not None and cache is not None:
        res=T.audit((work/(mod+".lean")).read_text(),log,rc,NATIVE[mod])
        if res["status"]=="PASS":
            ent=cache/keys[mod];ent.mkdir(parents=True,exist_ok=True)
            shutil.copy(work/(mod+".olean"),ent/(mod+".olean"));(ent/"log").write_text(log)
            (ent/"meta.json").write_text(json.dumps({"module":mod,"seconds":secs,"run":os.environ.get("GITHUB_RUN_ID","local")}))
            used.add(keys[mod]);created.add(keys[mod])
        print("side by side:",mod,res["status"],secs,flush=True)
    return rc,log,secs
def timeout_for(mod,rem):
    big=float(os.environ.get("NATIVE_MODULE_MIN","150"))*60
    return f"{int(min(big if mod.startswith(('C49','Congruence','Band','B49')) else 60*60,rem))}s"
result={};ok=True;group_failed=False
for mod,count in list(CLOSURE.items())+list(NATIVE.items()):
    src=source(mod)
    if mod in GEN:
        pins=dict((l.split()[1],l.split()[0]) for l in (Path(GEN[mod])/"SHA256SUMS").read_text().splitlines())
        assert T.sha(src)==pins["./"+mod+".lean"],"custody source differs from its SHA256SUMS: "+mod
    if mod in CLOSURE and T.sha(src)!=pinned["modules"][mod]["source_sha256"]:
        result[mod]={"status":"FAIL","issues":["source differs from T032 receipt"]};ok=False;print(mod,"FAIL source differs from T032");break
    if mod in CHAIN:
        issues=["no chain artifacts given"] if chains is None else CHAIN[mod]()
        if issues:
            result[mod]={"status":"FAIL","issues":issues};ok=False;print(mod,"FAIL",issues,flush=True);break
    shutil.copy(src,work);shutil.copy(src,out)
    key=keys[mod]
    ent=cache/key if cache else None
    if mod in PAR and not futures and not (ent is not None and (ent/"meta.json").exists()):
        rem=BUDGET-(time.time()-T0)
        if rem>=300:
            for m in PAR:
                if cache is not None and (cache/keys[m]/"meta.json").exists():continue
                if deferred(m):continue
                iss=CHAIN[m]() if m in CHAIN else []
                if iss:continue
                shutil.copy(source(m),work);futures[m]=pool.submit(build_side,m)
            print("compiling side by side:",sorted(futures),flush=True)
    cached=ent is not None and (ent/"meta.json").exists()
    if not cached and deferred(mod):
        result[mod]={"status":"DEFERRED","issues":["compiled in another job of this run"]};any_deferred=True
        print(mod,"DEFERRED",flush=True)
        if mod==PAR[-1]:break
        continue
    if cached:
        meta=json.loads((ent/"meta.json").read_text())
        shutil.copy(ent/(mod+".olean"),work/(mod+".olean"));log=(ent/"log").read_text()
        (out/"logs"/(mod+".log")).write_text(log);used.add(key)
        result[mod]=dict(T.audit((work/(mod+".lean")).read_text(),log,0,count),seconds=meta["seconds"],source_sha256=T.sha(src),
                         reused_from_run=meta["run"])
    else:
        rem=BUDGET-(time.time()-T0)
        if rem<300 and mod not in futures:
            result[mod]={"status":"NOT_RUN","issues":["time budget spent; the next run resumes from the module cache"]}
            ok=False;print(mod,"NOT_RUN time budget",flush=True);break
        rc,log,secs=futures[mod].result() if mod in futures else compile_(mod,timeout_for(mod,rem))
        if rc is None:
            result[mod]={"status":"NOT_RUN","issues":["time budget spent; the next run resumes from the module cache"]}
            ok=False;print(mod,"NOT_RUN time budget",flush=True)
            if mod in PAR and mod!=PAR[-1]:group_failed=True;continue
            break
        (out/"logs"/(mod+".log")).write_text(log)
        result[mod]=dict(T.audit((work/(mod+".lean")).read_text(),log,rc,count),seconds=secs,source_sha256=T.sha(src))
        if ent is not None and result[mod]["status"]=="PASS":
            ent.mkdir(parents=True,exist_ok=True);shutil.copy(work/(mod+".olean"),ent/(mod+".olean"));(ent/"log").write_text(log)
            (ent/"meta.json").write_text(json.dumps({"module":mod,"seconds":result[mod]["seconds"],"run":os.environ.get("GITHUB_RUN_ID","local")}))
            used.add(key);created.add(key)
    print(mod,result[mod]["status"],result[mod]["issues"][:5],flush=True)
    if mod.startswith(("C49","Congruence","Band","B49")) and "reused_from_run" not in result[mod]:
        print("PROFILE",mod,flush=True)
        for line in log.splitlines():
            if " took " in line or ": error" in line:print("  "+line[:300])
    if mod in NATIVE:
        for line in log.splitlines():
            if "depends on axioms" in line or "does not depend on any axioms" in line:print("  ",line)
    if result[mod]["status"]!="PASS":
        print("ERRORS",mod);keep=False
        for line in log.splitlines():
            if re.match(r"^\S+\.lean:\d+:\d+: ",line):keep=": error" in line
            if keep:print("  "+line)
        sys.stdout.flush();ok=False
        if mod in PAR and mod!=PAR[-1]:group_failed=True;continue
        break
    if mod==PAR[-1] and (group_failed or any_deferred):break
pool.shutdown(wait=True)
if cache is not None:
    for d in cache.iterdir():
        if d.name not in used:shutil.rmtree(d)
for x in ("lean-toolchain","lake-manifest.json"):shutil.copy(wl/x,out)
shutil.copy(F/"native_short_import_ci.py",out)
head=subprocess.run(["git","rev-parse","HEAD"],cwd=wl,capture_output=True,text=True).stdout.strip()
(out/"new_cache_entries.txt").write_text("".join(k+"\n" for k in sorted(created)))
status="NATIVE_SHORT_IMPORT_DEFERRED" if ok and any_deferred else "NATIVE_SHORT_IMPORT_PASS" if ok and all(result.get(m,{}).get("status")=="PASS" for m in list(CLOSURE)+list(NATIVE)) else "FAILED"
(out/"receipts.json").write_text(json.dumps({"status":status,"weil_lab_head":head,"pinned_closure_receipt":T032,"modules":result,
    "scope":"Kernel check of the genuine Short.lean import closure (TailWire, Attachment, ReturnBridge and pinned WeilDefect modules) and of the native-checks modules that import it, among them CR-ALP-049's energy congruence (Congruence049) and its corrected-energy margin on the 60-mode band (B49Proofs), both on the literal form. Not covered: 049's residual and tail bounds beyond the band, any Checks object, any PSD of SectorInput. No admission."},indent=1)+"\n")
print(status,"weil-lab HEAD",head)
