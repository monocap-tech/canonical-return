# integer replica of FreqPoleCore.lean
from math import isqrt
from diag_replica import *

C={}
C['expHalfL']=lit(expS(ofQ(11,20)))
C['expNegHalfL']=lit(expS(ofQ(-11,20)))
C['expAL']=lit(expS(ofQ(11,10)))
_r=isqrt(11*S*S//10)
C['rootAL']=(_r,_r+1)
_p0=psiRe((0,0)); assert _p0[2]
C['psiQL']=lit(_p0[0])
def psiOne():
    u=ofQ(1,129); q=mul(u,u)
    s0=horner(beta,q,(0,0))[0]
    ln,ok=lnB(ofQ(129*129,1))
    acc=(0,0)
    for m in range(128): acc=add(acc,ofQ(1,m+1))
    return sub(widen(sub(sub(divN(ln,2),divN(u,2)),s0),1000),acc),ok
_p1=psiOne(); assert _p1[1]
C['psiOneL']=lit(_p1[0])
EH,EM,EA,SA,PQ,P1=(C[k] for k in ('expHalfL','expNegHalfL','expAL','rootAL','psiQL','psiOneL'))
ROOTN={2:root[2],3:root[3],4:ofQ(2,1),5:root[5],7:root[7],8:root[8],9:ofQ(3,1)}
def b0B(e): return divN(add(EH,EM) if e else sub(EM,EH),2)
def b1B(e): return divN(sub(EM,EH) if e else add(EH,EM),4)
def bmB(e): 
    s=divN(sub(EA,E1),2)
    return add(s,ofQ(11,10)) if e else sub(s,ofQ(11,10))
def ibB(e):
    x=mul(EM,bmB(e)); return x if e else neg(x)
S1=sub(ONE,LOG[2])
S2=add(add(sub(scale(2,PQ),scale(2,P1)),scale(2,LOG[2])),ofQ(6,1))
G0=sub(PQ,LOGPI)
def pnB(e,n):
    t=mul(ROOTN[n],EM); u=div(EH,ROOTN[n])
    return divN(add(t,u) if e else sub(t,u),2)
def ecC(e,n):
    ex=mul(mul(mul(E1,E1),mul(E1,E1)),E1)
    for _ in range(n): ex=mul(ex,E4)
    beta_=ofQ(4*n+5,2)
    num=mul(ex,sub(mul(beta_,b0B(e)),b1B(e)))
    t=div(num,ofQ((4*n+5)**2-1,4))
    return t if e else neg(t)
EC={e:[lit(ecC(e,n)) for n in range(44)] for e in (True,False)}
def ecS(e,v2):
    acc=(0,0)
    for n,t in enumerate(EC[e]):
        acc=add(acc,div(t,add(ofQ((4*n+5)**2,4),v2)))
    return widen(acc,1)
def primeB(e,v):
    b0=b0B(e); b1=b1B(e); acc=(0,0); ok=True
    for n in (2,3,4,5,7,8,9):
        s,c,o=trig(n,v); ok&=o
        t=sub(mul(v,add(pnB(e,n),mul(b0,c))),mul(b1,s))
        acc=add(acc,mul(WW[n],t))
    return acc,ok
def pole(e,j):
    """boxes of bE e (some j) none and cE e (some j) none"""
    v=(fl(5*j*PI[0],11),ce(5*j*PI[1],11))
    y=divN(v,2)
    im,o0=imPsi(y)
    re0,_,o1=psiRe(y)
    pm,o2=primeB(e,v)
    v2=mul(v,v)
    q=add(v2,ofQ(1,4))
    d=mul(SA,q)
    b0=b0B(e); b1=b1B(e)
    cm=div(scale(2,mul(v,b0)),d)
    pmp=div(scale(2,pm),d)
    lam=sub(re0,PQ)
    rs=div(im,scale(2,v))
    iq=div(ONE,q)
    s3=sub(div(lam,scale(2,v2)),scale(2,iq))
    inner=add(add(sub(ibB(e),scale(2,b0)),mul(b1,sub(S1,sub(rs,iq)))),mul(divN(b0,4),sub(S2,s3)))
    esp=sub(div(inner,q),ecS(e,v2))
    gam=sub(add(mul(G0,cm),mul(lam,sub(cm,div(b0,mul(SA,v))))),mul(div(scale(2,v),SA),esp))
    t=scale(2,mul(cm,bmB(e)))
    bmp=add(sub(t if e else neg(t),pmp),gam)
    cp=sub(mul(ofQ(*dcap(j)),cm),pmp)
    return bmp,cp,o0 and o1 and o2
