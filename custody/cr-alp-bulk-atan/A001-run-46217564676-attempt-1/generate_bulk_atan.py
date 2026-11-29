#!/usr/bin/env python3
"""Bulk original 046 shifted arctangent: one Lean module per frequency j=1..85.

Usage: generate_bulk_atan.py SRC OUT PI_DATA PILOT_DATA
"""
import hashlib,json,sys
from pathlib import Path
src,out,pi_data,pilot_data=map(Path,sys.argv[1:5]);out.mkdir(parents=True,exist_ok=True)
raw=src.read_bytes();blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
assert blob=="554e7ab54da4545987d89aa660a4abe6c951cb63"
code=raw.decode();marker="# Euler-Maclaurin with derivative";assert code.count(marker)==1
env={"__file__":str(src.resolve()),"__name__":"alp046_bulk_atan"}
exec(compile(code.split(marker)[0],str(src),"exec"),env)
I,S,F=env["I"],env["S"],env["F"];pi=env["PI"];NUF=env["NUF"]
assert env["QUARTER"].l==env["QUARTER"].h==S//4
def ends(a):return [str(a.l),str(a.h)]
def box(a):return "⟨"+", ".join(ends(a))+"⟩"
def arr(rows):return ",\n  ".join(box(a) for a in rows)
def mulok(a,b,c):return all(c.l*S<=i*j<=c.h*S for i in (a.l,a.h) for j in (b.l,b.h))
def divok(a,b,c):return b.l>0 and all(c.l*j<=i*S<=c.h*j for i in (a.l,a.h) for j in (b.l,b.h))
assert ends(pi)==json.loads(pi_data.read_text())["cases"]["Pi"]["endpoints"]
pilot=json.loads(pilot_data.read_text())
shift=env["QUARTER"]+512;assert ends(shift)==pilot["shift"]
freqs={};hashes={}
for j in range(1,86):
    nu=j*NUF;half=nu/2;w=half/shift;v=-w.sq()
    assert w.l>0 and w.up()<=F(1,3)
    assert mulok(I(j),NUF,nu) and divok(nu,I(2),half) and divok(half,shift,w) and mulok(w,w,-v)
    t=w;ts=[t];ms=[];z=I(0)
    for i in range(400):
        term=t/(2*i+1);nt=t*v
        assert divok(t,I(2*i+1),term) and mulok(t,v,nt)
        ms.append(term);ts.append(nt);z+=term;t=nt
    result=z.widen(1)
    assert ends(result)==ends(env["atan"](w))
    if j==85:assert ends(w)==pilot["atanArg"] and ends(result)==pilot["traces"]["Atan"]["out"]
    tag=f"J{j:03d}";mod="Atan"+tag
    X=f"(((({j}:ℤ):ℝ)*(Real.pi/(11/5))/2)/(2049/4))"
    lean=f"""import BulkAtanReceiver
namespace CRALP.BulkAtan.{tag}
open Finset
open scoped BigOperators
open CRALP.GridTrace CRALP.SignedGridSeries CRALP.DirectedEvaluation CRALP.DirectedInterval
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def nu : Grid := {box(nu)}
def half : Grid := {box(half)}
def w : Grid := {box(w)}
def v : Grid := {box(v)}
def ts : Array Grid := #[{arr(ts)}]
def ms : Array Grid := #[{arr(ms)}]
theorem tSize : ts.size = 401 := by decide
theorem mSize : ms.size = 400 := by decide
def t (i : ℕ) : Grid := if h : i < 401 then ts[i]'(by rw [tSize]; exact h) else ⟨1,0⟩
def mid (i : ℕ) : Grid := if h : i < 400 then ms[i]'(by rw [mSize]; exact h) else ⟨1,0⟩
def out : Grid := {box(result)}
theorem initial : t 0 = w := by decide
theorem allSteps : ∀ i : Fin 400, logStep v t mid i := by decide
theorem lowerSum : out.lo=(∑ i ∈ range 400, (mid i).lo)-1 := by decide
theorem upperSum : out.hi=(∑ i ∈ range 400, (mid i).hi)+1 := by decide
theorem atanActual : Encl out (Real.arctan {X}) :=
  atanPair {j} nu half w v out t mid (by decide) (by decide) (by decide) (by decide) (by decide)
    initial allSteps lowerSum upperSum
end CRALP.BulkAtan.{tag}
#print axioms CRALP.BulkAtan.{tag}.atanActual
"""
    data=lean.encode();(out/(mod+".lean")).write_bytes(data)
    hashes[mod+".lean"]=hashlib.sha256(data).hexdigest()
    freqs[tag]={"j":j,"w":ends(w),"v":ends(v),"Atan":ends(result)}
blob_out=(json.dumps({"source_blob":blob,"scale":str(S),"frequencies":freqs},indent=1)+"\n").encode()
(out/"atan-results.json").write_bytes(blob_out);hashes["atan-results.json"]=hashlib.sha256(blob_out).hexdigest()
(out/"generated.sha256").write_text("".join(f"{hashes[k]}  {k}\n" for k in sorted(hashes)))
print("frequencies",len(freqs))
