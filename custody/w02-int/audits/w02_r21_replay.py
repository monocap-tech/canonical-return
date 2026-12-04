"""Independent assembly/sign replay of R2.1 saved directed moment boxes.
No regeneration of primitive integrals; those remain evaluator obligations.
"""
import argparse, hashlib, json
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import numpy as np

def load(p,h):
    assert hashlib.sha256(p.read_bytes()).hexdigest()==h,p
    with np.load(p,allow_pickle=False) as z:
        return {k:z[k] for k in z.files}
def f(x): return np.vectorize(lambda y:F(str(y)),otypes=[object])(x)
def pos(A,k):
    # Independent exact rational Schur elimination, not Bareiss.
    n=len(A); B=[[F(int(A[i,j])-(k if i==j else 0)) for j in range(n)] for i in range(n)]
    for j in range(n):
        p=B[j][j]
        if p<=0:return False
        for i in range(j+1,n):
            for l in range(i,n):
                B[l][i]=B[i][l]=B[i][l]-B[i][j]*B[l][j]/p
    return True
def main():
    a=argparse.ArgumentParser()
    a.add_argument("receiver",type=Path);a.add_argument("comparison",type=Path)
    a.add_argument("out",type=Path);a=a.parse_args()
    rec=json.loads((a.out/"result.json").read_text())
    assert rec["status"]=="PASS_PILOT" and rec["production_evaluated"] is True
    assert rec["columns"]==32 and rec["cells"]==131072
    v=load(a.receiver,"834d894be2bdac4bf7851d18862b203e7b234a68b6116f7d7d00a9c781929dac")
    old=load(a.comparison,"22de4a0d48fa2d6a0899bbdd97189bd9d0b64c003334fbcb0d69222ab55367e6")
    z=load(a.out/"pole-comparison.npz",rec["comparison_sha256"])
    c=1+F(str(v["delta"]))*(1+1/F(str(v["t"])))
    mu=F(str(v["mu"]));assert mu==F(53,10000) and c==F(str(z["c"]))
    e,ell,gup=(F(str(z[k])) for k in ("e","ell","gup"))
    W=f(z["W0"]);T=f(z["shift"]);assert W.shape==T.shape==(1,32)
    assert e>=0 and ell>=sum(abs(x) for x in T.flat)
    # Independent rational exp(2) Taylor enclosure. Tail bounded by
    # twice first omitted term since successive ratio <=2/201.
    ep=sum((F(2)**k/factorial(k) for k in range(200)),F(0))
    epup=ep+2*F(2)**200/factorial(200)
    ggup=(epup-1/epup)/2-2
    assert 0<ggup<=gup<2
    lo=f(z["Wlo"]);hi=f(z["Whi"])
    for name in ("GV","GU","GMU","W"):
        l,h=f(z[name+"lo"]),f(z[name+"hi"])
        assert l.shape==h.shape==(32,) and all(x<=y for x,y in zip(l,h))
    l=f(z["GUlo"])+c*(f(z["GVlo"])-f(z["GMUhi"]))
    h=f(z["GUhi"])+c*(f(z["GVhi"])-f(z["GMUlo"]))
    assert all(a<=b<=d<=q for a,b,d,q in zip(lo,l,h,hi))
    assert all(a<=b<=d for a,b,d in zip(lo,W.flat,hi))
    assert e>=sum(max(abs(x-a),abs(b-x)) for a,b,x in zip(lo,hi,W.flat))
    eye=np.eye(32,dtype=object)
    correction=W.T@T+T.T@W+c*gup*(T.T@T)+2*ell*e*eye
    assert np.array_equal(correction,f(z["correction"]))
    H=f(old["H"]);newH=H+correction
    assert np.array_equal(newH,f(z["Hnew"]))
    E=f(v["E"]);P=f(v["penalty"]);er=F(str(v["energy_error"]))
    L=E-P-newH/mu-er*eye
    assert np.array_equal(L,f(z["Lnew"]))
    scale=int(z["scale"]);assert scale==10**14
    def grid(B):return np.vectorize(lambda x:int(x*scale//1),otypes=[object])(B)-32*eye
    A=grid(E-P-H/mu-er*eye);B=grid(L)
    assert np.array_equal(A,f(old["integer_comparison"]))
    assert np.array_equal(A,f(z["old_integer"])) and np.array_equal(B,f(z["new_integer"]))
    def check(A,value):
        if value is None:
            assert not pos(A,0);return None
        k=F(value)*scale;assert k.denominator==1 and k>=0
        k=int(k);assert pos(A,k) and not pos(A,k+1)
        return k
    ka=check(A,rec["old_best"]);kb=check(B,rec["new_best"])
    assert ka is not None and F(ka,scale)>=F(143829187,10**14)
    assert rec["improved"]==(kb is not None and kb>ka)
    print("PASS independently replayed moment transport, fixed shift, both exact grid margins")
    print("old",rec["old_best"],"new",rec["new_best"],"improved",rec["improved"])
    print("No regeneration of primitive intervals or new rank; inherited source hypotheses remain.")
if __name__=="__main__": main()
