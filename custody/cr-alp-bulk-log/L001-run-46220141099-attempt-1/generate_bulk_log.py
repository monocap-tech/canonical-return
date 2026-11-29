#!/usr/bin/env python3
"""Bulk original 046 shifted logarithm: one Lean module per frequency j=1..85.

Usage: generate_bulk_log.py SRC OUT PI_DATA LOG_DATA
"""
import hashlib,json,sys
from pathlib import Path
src,out,pi_data,log_data=map(Path,sys.argv[1:5]);out.mkdir(parents=True,exist_ok=True)
raw=src.read_bytes();blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
assert blob=="554e7ab54da4545987d89aa660a4abe6c951cb63"
code=raw.decode();marker="# Euler-Maclaurin with derivative";assert code.count(marker)==1
env={"__file__":str(src.resolve()),"__name__":"alp046_bulk_log"}
exec(compile(code.split(marker)[0],str(src),"exec"),env)
I,S,F=env["I"],env["S"],env["F"];pi=env["PI"];NUF=env["NUF"]
assert env["QUARTER"].l==env["QUARTER"].h==S//4
def ends(a):return [str(a.l),str(a.h)]
def box(a):return "⟨"+", ".join(ends(a))+"⟩"
def arr(rows):return ",\n  ".join(box(a) for a in rows)
def mulok(a,b,c):return all(c.l*S<=i*j<=c.h*S for i in (a.l,a.h) for j in (b.l,b.h))
def divok(a,b,c):return b.l>0 and all(c.l*j<=i*S<=c.h*j for i in (a.l,a.h) for j in (b.l,b.h))
assert ends(pi)==json.loads(pi_data.read_text())["cases"]["Pi"]["endpoints"]
LOG2=env["LOG2"]
assert ends(LOG2)==json.loads(log_data.read_text())["reduced"]["2"]["endpoints"]
shift=env["QUARTER"]+512;xsq=shift.sq();assert xsq.l==xsq.h==2049*2049*S//16
freqs={};hashes={}
for j in range(1,86):
    nu=j*NUF;half=nu/2;ysq=half.sq();total=xsq+ysq
    x=total;k=0
    while x.l+x.h>4*S:x=x/2;k+=1
    assert x.l+x.h>=2*S
    red=total/(2**k);assert (red.l,red.h)==(x.l,x.h)
    u=(red-1)/(red+1);v=u.sq()
    assert u.l>0 and u.up()<F(7,20)
    assert mulok(I(j),NUF,nu) and divok(nu,I(2),half) and mulok(half,half,ysq)
    assert divok(total,I(2**k),red) and divok(red-1,red+1,u) and mulok(u,u,v)
    t=u;ts=[t];ms=[];z=I(0)
    for i in range(400):
        term=t/(2*i+1);nt=t*v
        assert divok(t,I(2*i+1),term) and mulok(t,v,nt)
        ms.append(term);ts.append(nt);z+=term;t=nt
    ser=(2*z).widen(1)
    assert ends(ser)==ends(env["log_series"](red))
    full=ser+k*LOG2;result=full/2
    assert ends(full)==ends(env["log"](total)) and ends(result)==ends(env["log"](total)/2)
    assert divok(full,I(2),result)
    tag=f"J{j:03d}";mod="Log"+tag
    X=f"((2049/4)^2+(((({j}:ℤ):ℝ)*(Real.pi/(11/5)))/2)^2)"
    defs="".join(f"def {n} : Grid := {box(a)}\n" for n,a in (("nu",nu),("half",half),("ysq",ysq),("total",total),("red",red),("u",u),("v",v),("ser",ser),("full",full),("out",result)))
    lean=f"""import BulkLogReceiver
namespace CRALP.BulkLog.{tag}
open Finset
open scoped BigOperators
open CRALP.GridTrace CRALP.SignedGridSeries CRALP.DirectedEvaluation CRALP.DirectedInterval
set_option maxRecDepth 200000
set_option maxHeartbeats 0
{defs}def ts : Array Grid := #[{arr(ts)}]
def ms : Array Grid := #[{arr(ms)}]
theorem tSize : ts.size = 401 := by decide
theorem mSize : ms.size = 400 := by decide
def t (i : ℕ) : Grid := if h : i < 401 then ts[i]'(by rw [tSize]; exact h) else ⟨1,0⟩
def mid (i : ℕ) : Grid := if h : i < 400 then ms[i]'(by rw [mSize]; exact h) else ⟨1,0⟩
theorem initial : t 0 = u := by decide
theorem allSteps : ∀ i : Fin 400, logStep v t mid i := by decide
theorem lowerSum : ser.lo=2*(∑ i ∈ range 400, (mid i).lo)-1 := by decide
theorem upperSum : ser.hi=2*(∑ i ∈ range 400, (mid i).hi)+1 := by decide
theorem logActual : Encl out (Real.log {X}/2) :=
  logPair {j} {k} nu half ysq total red u v ser full out t mid
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    initial allSteps lowerSum upperSum (by decide) (by decide) (by decide)
end CRALP.BulkLog.{tag}
#print axioms CRALP.BulkLog.{tag}.logActual
"""
    data=lean.encode();(out/(mod+".lean")).write_bytes(data)
    hashes[mod+".lean"]=hashlib.sha256(data).hexdigest()
    freqs[tag]={"j":j,"k":k,"u":ends(u),"v":ends(v),"Series":ends(ser),"Full":ends(full),"Log":ends(result)}
blob_out=(json.dumps({"source_blob":blob,"scale":str(S),"frequencies":freqs},indent=1)+"\n").encode()
(out/"log-results.json").write_bytes(blob_out);hashes["log-results.json"]=hashlib.sha256(blob_out).hexdigest()
(out/"generated.sha256").write_text("".join(f"{hashes[k]}  {k}\n" for k in sorted(hashes)))
print("frequencies",len(freqs),"k values",sorted({v["k"] for v in freqs.values()}))
