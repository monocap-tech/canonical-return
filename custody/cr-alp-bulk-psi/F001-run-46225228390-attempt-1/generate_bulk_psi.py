#!/usr/bin/env python3
"""Finite Euler-Maclaurin expression of the original 046 psi_pair(1/4, nu_j/2): one Lean module per j.

Usage: generate_bulk_psi.py SRC OUT PI_DATA J [J ...]
"""
import hashlib,json,sys
from pathlib import Path
src,out,pi_data=map(Path,sys.argv[1:4]);js=[int(a) for a in sys.argv[4:]];out.mkdir(parents=True,exist_ok=True)
assert js and all(1<=j<=85 for j in js)
raw=src.read_bytes();blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
assert blob=="554e7ab54da4545987d89aa660a4abe6c951cb63"
code=raw.decode();marker="def exp_pos(x):";assert code.count(marker)==1
env={"__file__":str(src.resolve()),"__name__":"alp046_bulk_psi"}
exec(compile(code.split(marker)[0],str(src),"exec"),env)
I,S,F,BER,pi,NUF=(env[k] for k in ("I","S","F","BER","PI","NUF"))
assert env["M"]==90 and env["SHIFT"]==512
def ends(a):return [str(a[0]),str(a[1])]
def pair(a):return (a.l,a.h)
assert ends(pair(pi))==json.loads(pi_data.read_text())["cases"]["Pi"]["endpoints"]
# Mirrors of the Lean grid operations, on (lo,hi) integer pairs.
fl=lambda n,d:n//d
ce=lambda n,d:-((-n)//d)
def point(z):return (z*S,z*S)
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def minus(a,b):return (a[0]-b[1],a[1]-b[0])
def negative(a):return (-a[1],-a[0])
def gmul(a,b):
    z=[x*y for x in a for y in b];return (fl(min(z),S),ce(max(z),S))
def gdiv(a,b):
    assert b[0]>0 and b[1]>0
    return (min(fl(x*S,y) for x in a for y in b),max(ce(x*S,y) for x in a for y in b))
def gsum(f,n):
    t=point(0)
    for i in range(n):t=plus(t,f(i))
    return t
def box(a):return f"⟨{a[0]}, {a[1]}⟩"
def arr(rows):return ",\n  ".join(box(a) for a in rows)
num=[BER[2*(i+1)].numerator for i in range(90)];dn=[BER[2*(i+1)].denominator for i in range(90)]
bg=[gdiv(point(num[i]),point(dn[i]*(2*(i+1)))) for i in range(90)]
bb=[gdiv(point(num[i]),point(dn[i])) for i in range(90)]
for i in range(90):
    assert bg[i]==pair(I(BER[2*(i+1)]/(2*(i+1)))) and bb[i]==pair(I(BER[2*(i+1)]))
hashes={};results={}
def emit(name,text):
    data=text.encode();(out/name).write_bytes(data);hashes[name]=hashlib.sha256(data).hexdigest()
emit("PsiBer.lean",f"""/-! Numerators and denominators of B_2, B_4, ..., B_180 as computed by the original 046 recursion. -/
namespace CRALP.PsiBer
set_option maxRecDepth 200000
def numA : Array Int := #[{", ".join(map(str,num))}]
def dnA : Array Int := #[{", ".join(map(str,dn))}]
def num (i : Nat) : Int := numA.getD i 0
def dn (i : Nat) : Int := dnA.getD i 0
end CRALP.PsiBer
""")
sx=lambda m:gdiv(point(4*m+1),point(4))
for j in js:
    half=gdiv(gmul(point(j),pair(NUF)),point(2));yI=(j*NUF)/2;assert half==pair(yI)
    def den(m):return plus(gmul(sx(m),sx(m)),gmul(half,half))
    h=[]
    for m in range(513):
        d=den(m);assert d[0]>0 and d[1]>0
        a=gdiv(sx(m),d);b=gdiv(negative(half),d);h.append((a,b,minus(gmul(a,a),gmul(b,b))))
    xx=env["QUARTER"]+512
    lr=pair(env["log"](xx.sq()+yI.sq())/2);li=pair(env["atan"](yI/xx))
    z0,z1,u0=h[512];u1=plus(gmul(z0,z1),gmul(z1,z0))
    p=[(u0,u1)]
    for i in range(89):
        a,b=p[-1];p.append((minus(gmul(a,u0),gmul(b,u1)),plus(gmul(a,u1),gmul(b,u0))))
    re=minus(minus(minus(lr,gdiv(z0,point(2))),gsum(lambda i:gmul(bg[i],p[i][0]),90)),gsum(lambda m:h[m][0],512))
    im=minus(minus(minus(li,gdiv(z1,point(2))),gsum(lambda i:gmul(bg[i],p[i][1]),90)),gsum(lambda m:h[m][1],512))
    tr=plus(plus(plus(z0,gdiv(u0,point(2))),gsum(lambda i:gmul(bb[i],minus(gmul(p[i][0],z0),gmul(p[i][1],z1))),90)),gsum(lambda m:h[m][2],512))
    # The original routine, unchanged, with its 10^50 raw-unit remainder widening.
    orig=env["psi_pair"](env["QUARTER"],yI)
    for mine,theirs in zip((re,im,tr),orig):
        assert (mine[0]-10**50,mine[1]+10**50)==pair(theirs),"differs from the original routine"
    tag=f"J{j:03d}";mod="Psi"+tag
    Y=f"(((({j}:ℤ):ℝ)*(Real.pi/(11/5)))/2)"
    Lr=f"(Real.log ((2049/4)^2+(((({j}:ℤ):ℝ)*(Real.pi/(11/5)))/2)^2)/2)"
    Li=f"(Real.arctan (((({j}:ℤ):ℝ)*(Real.pi/(11/5))/2)/(2049/4)))"
    y=f"CRALP.BulkLog.{tag}.half";lrn=f"CRALP.BulkLog.{tag}.out";lin=f"CRALP.BulkAtan.{tag}.out"
    defs="".join(f"def {n} : Grid := {box(a)}\n" for n,a in (("z0",z0),("z1",z1),("u0",u0),("u1",u1),("re",re),("im",im),("tr",tr)))
    emit(mod+".lean",f"""import BulkPsiReceiver
import PsiBer
import AtanJ{j:03d}
import LogJ{j:03d}
namespace CRALP.BulkPsi.{tag}
open CRALP.GridTrace CRALP.PsiBer
set_option maxRecDepth 200000
set_option maxHeartbeats 0
{defs}def p0s : Array Grid := #[{arr([a for a,b in p])}]
def p1s : Array Grid := #[{arr([b for a,b in p])}]
def p0 (i : ℕ) : Grid := p0s.getD i ⟨1,0⟩
def p1 (i : ℕ) : Grid := p1s.getD i ⟨1,0⟩
theorem halfEq : {y} = halfG {j} := by decide +kernel
theorem berAll : ∀ i : Fin 90, berOK num dn i.val := by decide +kernel
theorem denPos : ∀ m : Fin 513, 0 < (den {y} m.val).lo ∧ 0 < (den {y} m.val).hi := by decide +kernel
theorem z0Eq : z0 = h0 {y} 512 := by decide +kernel
theorem z1Eq : z1 = h1 {y} 512 := by decide +kernel
theorem u0Eq : u0 = ht {y} 512 := by decide +kernel
theorem u1Eq : u1 = plus (gmul z0 z1) (gmul z1 z0) := by decide +kernel
theorem p00 : p0 0 = u0 := by decide +kernel
theorem p10 : p1 0 = u1 := by decide +kernel
theorem powers : ∀ i : Fin 89, p0 (i.val+1) = minus (gmul (p0 i.val) u0) (gmul (p1 i.val) u1) ∧
    p1 (i.val+1) = plus (gmul (p0 i.val) u1) (gmul (p1 i.val) u0) := by decide +kernel
theorem reEq : re = reG num dn {y} z0 {lrn} p0 := by decide +kernel
theorem imEq : im = imG num dn {y} z1 {lin} p1 := by decide +kernel
theorem trEq : tr = trG num dn {y} z0 z1 u0 p0 p1 := by decide +kernel
theorem psiActual :
    Encl re (reR num dn {Y} {Lr}) ∧
    Encl im (imR num dn {Y} {Li}) ∧
    Encl tr (trR num dn {Y}) := by
  have hy : Encl {y} {Y} := by
    rw [halfEq]
    exact halfSound {j}
  exact psiSound num dn {y} z0 z1 u0 u1 {lrn} {lin} re im tr p0 p1
    hy CRALP.BulkLog.{tag}.logActual CRALP.BulkAtan.{tag}.atanActual berAll denPos
    z0Eq z1Eq u0Eq u1Eq p00 p10 powers reEq imEq trEq
end CRALP.BulkPsi.{tag}
#print axioms CRALP.BulkPsi.{tag}.psiActual
""")
    results[tag]={"j":j,"z0":ends(z0),"z1":ends(z1),"u0":ends(u0),"u1":ends(u1),"lr":ends(lr),"li":ends(li),
        "re":ends(re),"im":ends(im),"tr":ends(tr),"original":[ends(pair(o)) for o in orig]}
emit("psi-results.json",json.dumps({"source_blob":blob,"scale":str(S),"remainder_widening_raw":str(10**50),"frequencies":results},indent=1)+"\n")
(out/"generated.sha256").write_text("".join(f"{hashes[k]}  {k}\n" for k in sorted(hashes)))
print("frequencies",len(results))
