#!/usr/bin/env python3
"""Shared numerics for the CR-ALP-049 band fit (generate_fit049.py, fit049_rebuild.py).

Pure Python. Runs 046's own code (src/audits/cr_alp_046_full_finite.py, hash-pinned) with its
frequency range N raised from 85 to 205, the band end of 049, and mirrors the Lean grid
operations (GridTrace, ResolventEnclosure) exactly on literal boxes.
"""
import hashlib,io,contextlib,json
from pathlib import Path
F_=Path(__file__).resolve().parent;ROOT=F_.parent.parent
SRC=ROOT/"src/audits/cr_alp_046_full_finite.py"
S=10**340
def ce(n,d):return -((-n)//d)
# ---- exact mirror of the Lean grid operations (d > 0 throughout)
def point(z):return (z*S,z*S)
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def minus(a,b):return (a[0]-b[1],a[1]-b[0])
def negative(a):return (-a[1],-a[0])
def gmul(a,b):z=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]);return (min(z)//S,ce(max(z),S))
def gdiv(a,b):
    assert b[0]>0 and b[1]>0
    return (min(a[0]*S//b[0],a[0]*S//b[1],a[1]*S//b[0],a[1]*S//b[1]),max(ce(a[0]*S,b[0]),ce(a[0]*S,b[1]),ce(a[1]*S,b[0]),ce(a[1]*S,b[1])))
def gsum(xs):
    acc=point(0)
    for x in xs:acc=plus(acc,x)
    return acc
def inbox(a,b):return b[0]<=a[0] and a[1]<=b[1]

def run046():
    """046's module text with N=205, executed up to its bareiss_prefix; build(k) also records
    c, Hb (for every mode of parity k up to 205), Hbb and the pole mass."""
    raw=SRC.read_bytes();assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()=="554e7ab54da4545987d89aa660a4abe6c951cb63"
    src=raw.decode();old="M=90;SHIFT=512;N=85";assert src.count(old)==1
    src=src.replace(old,"M=90;SHIFT=512;N=205");cut=src.index("def bareiss_prefix")
    ns={"__name__":"alp046_band","__file__":str(SRC)}
    with contextlib.redirect_stdout(io.StringIO()):exec(compile(src[:cut],str(SRC),"exec"),ns)
    b=src[src.index("def build(k):"):cut];mark=" H=[[Hss(i,j)";assert b.count(mark)==1
    b=b.replace(mark," PRIM[k]=dict(c=c,Hb=Hb,Hbb=Hbb,B=Bmass)\n return None\n"+mark,1)
    ns["PRIM"]={};exec(compile(b,"build","exec"),ns)
    for k in (1,2):ns["build"](k)
    return ns
U1,M1=10**260,10**10
def lit1(x):return (x.l//U1-M1,ce(x.h,U1)+M1)
def g1(t):return (t[0]*U1,t[1]*U1)
BAND={1:list(range(87,206,2)),2:list(range(86,205,2))}
LOW={1:list(range(1,86,2)),2:list(range(2,86,2))}
NB=60

def literals(ns):
    """Entry literals (046 intervals widened by 1e-70, in units of 10^260): band AI, hb, cm,
    th, pD for j=86..205, and the low AI, cm, Bm exactly as C49Prims has them."""
    I=ns["I"];W=ns["W"];TS=ns["TS"];trig=ns["trig"];nu=ns["nu"];A=ns["A"];L=ns["L"];P=ns["PRIM"]
    lit={}
    for j in range(1,206):
        k=1 if j%2 else 2
        th=sum((w*t[0] for w,t in zip(W,trig[j])),I(0))
        pd=sum((w*((L-t)/A*c+s/(A*nu[j])) for w,t,(s,c) in zip(W,TS,trig[j])),I(0))
        lit[j]=dict(ai=lit1(ns["AI"][j]),cm=lit1(P[k]["c"][j]),hb=lit1(P[k]["Hb"][j]),th=lit1(th),pd=lit1(pd))
    bm={k:lit1(P[k]["B"]) for k in (1,2)}
    return lit,bm

def lean_consts():
    pi=json.loads((ROOT/"custody/cr-alp-lean-03b2b1-constant-traces/run-46099447047-attempt-1/constant-traces.json").read_text())["cases"]["Pi"]["endpoints"]
    piB=(int(pi[0]),int(pi[1]))
    aB=gdiv(point(11),point(10));twoAinv=gdiv(point(2),aB)
    def vB(j):return gdiv(gmul(point(5*j),piB),point(11))
    return aB,twoAinv,vB

def pipeline(ns,lit,bm,V,Y):
    """Mirror of the Lean boxes, sector by sector. V[k]: frame-order 049 V (ints over 10^55);
    Y[k]: 59 x n fit (ints over 10^55). Returns every literal table and the final A boxes."""
    aB,twoAinv,vB=lean_consts()
    def dvv(i,j):return minus(gmul(vB(j),vB(j)),gmul(vB(i),vB(i)))
    def hssN(i,j,ai,aj):return gdiv(gmul(negative(twoAinv),minus(gmul(vB(j),ai),gmul(vB(i),aj))),dvv(i,j))
    def pN(i,j,ti,tj):return gdiv(gmul(gdiv(point(2),aB),minus(gmul(vB(j),ti),gmul(vB(i),tj))),dvv(i,j))
    gam=gdiv(point(72),point(25))
    out={}
    for k in (1,2):
        low,band=LOW[k],BAND[k];n=len(low)
        def lam(m):   # cm m / cm k with the sign of the sector made positive
            if k==1:return gdiv(g1(lit[m]["cm"]),g1(lit[k]["cm"]))
            return gdiv(negative(g1(lit[m]["cm"])),negative(g1(lit[k]["cm"])))
        def kap(m):
            last=band[-1]
            if k==1:return gdiv(g1(lit[m]["cm"]),g1(lit[last]["cm"]))
            return gdiv(negative(g1(lit[m]["cm"])),negative(g1(lit[last]["cm"])))
        # rows: R[a][r] = Bs(basis049 a, bank r)
        R=[[None]*NB for _ in range(n)]
        for a,i in enumerate(low):
            for r,j in enumerate(band):
                h1j=hssN(k,j,g1(lit[k]["ai"]),g1(lit[j]["ai"]))
                if a==0:R[a][r]=minus(h1j,gmul(gdiv(g1(lit[k]["cm"]),g1(bm[k])),g1(lit[j]["hb"])))
                else:R[a][r]=minus(hssN(i,j,g1(lit[i]["ai"]),g1(lit[j]["ai"])),gmul(lam(i),h1j))
        RL=[[(x[0]//10**290-1,ce(x[1],10**290)+1) for x in row] for row in R]   # V is large: rows need 1e-50
        Rg=[[(a*10**290,b*10**290) for a,b in row] for row in RL]
        Vg=[[(v*10**285,)*2 for v in row] for row in V[k]]
        Uc=[[gsum(gmul(Vg[a][p],Rg[a][r]) for a in range(n)) for p in range(n)] for r in range(NB)]
        UL=[[(x[0]//10**320-1,ce(x[1],10**320)+1) for x in row] for row in Uc]
        Ug=[[(a*10**320,b*10**320) for a,b in row] for row in UL]
        Yg=[[(y*10**285,)*2 for y in row] for row in Y[k]]
        Xc=[[Yg[r][p] if r<NB-1 else negative(gsum(gmul(kap(band[t]),Yg[t][p]) for t in range(NB-1))) for p in range(n)] for r in range(NB)]
        XL=[[(x[0]//10**320-1,ce(x[1],10**320)+1) for x in row] for row in Xc]
        Xg=[[(a*10**320,b*10**320) for a,b in row] for row in XL]
        def Lbox(r,t):
            i,j=band[r],band[t]
            if r==t:return minus(gam,g1(lit[i]["pd"]))
            if r<t:return negative(pN(i,j,g1(lit[i]["th"]),g1(lit[j]["th"])))
            return negative(pN(j,i,g1(lit[j]["th"]),g1(lit[i]["th"])))
        Lc=[[Lbox(r,t) for t in range(NB)] for r in range(NB)]
        LL=[[(x[0]//10**320-1,ce(x[1],10**320)+1) for x in row] for row in Lc]
        Lg=[[(a*10**320,b*10**320) for a,b in row] for row in LL]
        Tc=[[gsum(gmul(Ug[r][p],Xg[r][s]) for r in range(NB)) for s in range(n)] for p in range(n)]
        TL=[[(x[0]//10**320-1,ce(x[1],10**320)+1) for x in row] for row in Tc]
        Tg=[[(a*10**320,b*10**320) for a,b in row] for row in TL]
        Wc=[[gsum(gmul(Lg[r][t],Xg[t][s]) for t in range(NB)) for s in range(n)] for r in range(NB)]
        WL=[[(x[0]//10**320-1,ce(x[1],10**320)+1) for x in row] for row in Wc]
        Wg=[[(a*10**320,b*10**320) for a,b in row] for row in WL]
        Qc=[[gsum(gmul(Xg[r][p],Wg[r][s]) for r in range(NB)) for s in range(n)] for p in range(n)]
        QL=[[(x[0]//10**320-1,ce(x[1],10**320)+1) for x in row] for row in Qc]
        Qg=[[(a*10**320,b*10**320) for a,b in row] for row in QL]
        diag=minus(gdiv(point(3),point(4)),gdiv(point(1),point(10**12)))
        Ac=[[plus(minus(minus(diag if p==s else point(0),Tg[p][s]),Tg[s][p]),Qg[p][s]) for s in range(n)] for p in range(n)]
        out[k]=dict(RL=RL,UL=UL,XL=XL,LL=LL,TL=TL,WL=WL,QL=QL,A=Ac,n=n)
    return out

def frameV():
    V={int(k):v for k,v in json.loads((Path(__file__).resolve().parent/"congruence049_V.json").read_text()).items()}
    out={}
    for k in (1,2):
        ids=LOW[k][1:]+[k];P=[ids.index(2*a+k) for a in range(len(ids))]
        out[k]=[V[k][P[a]] for a in range(len(ids))]
    return out
