"""AZ: exact signed integer Gram enclosure, accelerated by Numba.
Specialized for the even parity; preserves the AY grid endpoints.
"""
import numpy as np
from math import isqrt
from fractions import Fraction as F
from numba import njit, prange
D=10**9; R=10**8; W=10**8; S=2**26; KL=636619772; KU=636619773
@njit(inline='always')
def term(v):
    if v==0: return 0,0
    m=v%8
    sn=1 if m==2 else (-1 if m==6 else 0)
    if sn==0: return 0,0
    if v<0: sn=-sn; v=-v
    if sn>0: return KL//v, -((-KU)//v)
    return (-KU)//v, -(KL//v)
@njit(parallel=True)
def block(j,k,r,s,diagonal):
    m,n=len(j),len(k)
    out=np.empty((m,n),np.int32); errs=np.empty((m,n),np.uint8)
    for a in prange(m):
        for b in range(n):
            lo,hi=term(j[a]-k[b]);l,h=term(j[a]+k[b]);lo+=l;hi+=h
            if j[a]==k[b]:lo+=D//2;hi+=D//2
            pl=r[a]*s[b]//R;pu=-((-((r[a]+1)*(s[b]+1)))//R)
            lower=(lo*(pl if lo>=0 else pu))//R
            upper=-((-(hi*(pu if hi>=0 else pl)))//R)
            ml=lower*S//D;mh=-((-upper*S)//D)
            if j[a]==k[b] and diagonal[a]>=0:
                dl=diagonal[a]*S;ml+=dl//W;mh+=-((-dl)//W)
            mm=(ml+mh)//2; er=max(mm-ml,mh-mm)
            assert -2**31<mm<2**31 and 0<=er<256
            out[a,b]=mm;errs[a,b]=er
    return out,errs

def roots(w):
    r=np.array([isqrt(int(x)*R*R//W) for x in w],dtype=np.int64)
    assert all(int(y)**2*W<=int(x)*R*R<(int(y)+1)**2*W for x,y in zip(w,r))
    return r

def checked_block(j,k,r,s,diag=None):
    assert np.all(j>0)&np.all(k>0)&np.all(j%2==0)&np.all(k%2==0)
    assert int(j.max())+int(k.max())<2**63
    prod=(int(r.max())+1)*(int(s.max())+1)
    assert prod<2**63 and (prod//R+1)*D<2**63
    assert (prod//(R*R)+2)*D*S<2**63
    if diag is None:diag=np.full(len(j),-1,dtype=np.int64)
    else:assert np.all(diag>=0)&np.all(diag<=W) and W*S<2**63
    return block(j,k,r,s,diag)
