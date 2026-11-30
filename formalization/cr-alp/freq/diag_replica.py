# integer replica of FreqDiagCore.lean
import re
from math import isqrt
from pathlib import Path
from freq_replica import *

def logU(u): return widen(scale(2,ser(mul(u,u),lambda k:1,lambda k:2*k+1,90,u)),2)
def ilog(fuel,m):
    c=0
    while fuel and m>=2: m//=2;c+=1;fuel-=1
    return c
def lnB(N):
    k=ilog(64,fl(4*N[0],3*S))
    x=divN(N,2**k)
    u=div(sub(x,ONE),add(x,ONE))
    ok=-S<=3*u[0] and 3*u[1]<=S
    return add(scale(k,LOG[2]),logU(u)),ok
_u=div(sub(divN(PI,4),ONE),add(divN(PI,4),ONE))
logpi_c=add(scale(2,LOG[2]),logU(_u))
LOGPI=lit(logpi_c)
bern=[ofQ(TN[2*i+2],D) for i in range(24)]
def horner(c,qr,qi):
    hr,hi=(0,0),(0,0)
    for i in reversed(range(24)):
        hr,hi=cmul(qr,qi,add(c[i],hr),hi)
    return hr,hi
def psiRe(y):
    """Re psi(1/4+iy), Re psi'(1/4+iy)"""
    y2=mul(y,y)
    N=add(ofQ(513*513,16),y2)
    ur=div(ofQ(513,4),N); ui=neg(div(y,N))
    qr,qi=cmul(ur,ui,ur,ui)
    s0=horner(beta,qr,qi); s1=horner(bern,qr,qi)
    ln,ok=lnB(N)
    reE=sub(sub(divN(ln,2),divN(ur,2)),s0[0])
    reE1=add(add(ur,divN(qr,2)),sub(mul(ur,s1[0]),mul(ui,s1[1])))
    a=(0,0);b=(0,0)
    for m in range(128):
        d=add(ofQ((4*m+1)**2,16),y2)
        t=div(ofQ(4*m+1,4),d); s=div(y,d)
        a=add(a,t); b=add(b,sub(mul(t,t),mul(s,s)))
    return sub(widen(reE,1000),a), add(widen(reE1,1000),b), ok
def e2sB(v):
    v2=mul(v,v);acc=(0,0);num=E1
    for m in range(44):
        d=add(ofQ((4*m+1)**2,4),v2)
        acc=add(acc,div(div(num,d),d));num=mul(num,E4)
    return widen(acc,1)
def trig(n,v):
    """sin and cos of v log n"""
    x=mul(v,LOG[n]); k=fl(x[0]+PI[0],2*PI[0])
    r=(x[0]-2*k*PI[1],x[1]-2*k*PI[0])
    ok=0<=k and -4*S<=r[0] and r[1]<=4*S
    s=sinS(r); h=sinS(divN(r,2))
    return s, sub(ONE,scale(2,mul(h,h))), ok
def pdB(v):
    acc=(0,0);ok=True
    for n in (2,3,4,5,7,8,9):
        s,c,o=trig(n,v); ok&=o
        t=add(mul(sub(ofQ(11,5),LOG[n]),c),div(s,v))
        acc=add(acc,mul(WW[n],t))
    return mul(ofQ(10,11),acc),ok
def cm2(e,v):
    P2=divN(add(add(E1,div(ONE,E1)),ofQ(2 if e else -2,1)),4)
    v2=mul(v,v); d=add(v2,ofQ(1,4))
    return div(div(mul(ofQ(40,11),mul(v2,P2)),d),d)
KBOX=ofQ(20,11)
# weights of the comparison form, read from Comparator.lean
_src=(Path(__file__).resolve().parent.parent/'Comparator.lean').read_text()
_blk=_src[_src.index('noncomputable def Dcap '):].split('\n\n')[0]
DCAP=[(int(a),int(b),int(c)) for a,b,c in re.findall(r'if j ≤ (\d+) then (\d+)/(\d+) else',_blk)]
DLAST=tuple(map(int,re.findall(r'(\d+)/(\d+)',_blk.strip().splitlines()[-1])[0]))
assert len(DCAP)==_blk.count('if j ≤')
def dcap(j):
    for k,p,q in DCAP:
        if j<=k: return p,q
    return DLAST
def diag(e,j):
    """boxes of bE e j j and cE e j j"""
    v=(fl(5*j*PI[0],11),ce(5*j*PI[1],11))
    y=divN(v,2)
    psi_im,o0=imPsi(y)
    re0,re1,o1=psiRe(y)
    pd,o2=pdB(v)
    v2=mul(v,v)
    c=cm2(e,v)
    c2=scale(2,c) if e else neg(scale(2,c))
    es=mul(v2,e2sB(v))
    inner=add(sub(div(psi_im,scale(4,v)),divN(re1,8)), es if e else neg(es))
    g=sub(sub(re0,LOGPI),mul(KBOX,inner))
    bd=add(sub(c2,pd),g)
    cd=sub(ofQ(*dcap(j)),pd)
    return bd,cd,o0 and o1 and o2
