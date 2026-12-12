#!/usr/bin/env python3
"""AX signed original arithmetic cross matrices, integer-grid intervals."""
from fractions import Fraction as F
from math import factorial,isqrt
import numpy as np
from pathlib import Path
# load verified elementary constants and prime list, without scanning.
exec(Path('aq_scan.py').read_text().split('weights=[]; tables=[]')[0])
# use higher precision phase seeds/tables, then round sparse phases to 1e9 grid.
D=10**14
# trig_pair uses exact Taylor and seed assertion at the current D.
# Existing table builds with Python ints, no array arithmetic until after rounding.
G=10**9
SAX=2**25
def _bound(x):
    return max(abs(int(np.min(x))),abs(int(np.max(x))))
def _check(*xs):
    assert sum(_bound(x) for x in xs)<2**63
def _product(x,y):
    assert _bound(x)*_bound(y)<2**63
def _rows(x):
    assert _bound(x)*x.shape[-1]<2**63

assert N//8192<8192 and 2*8*8192<=4*D
assert F(16*8192+2,D)+F(8*8192,D)**2+F(2,G)<F(4,G)
def phases(n,ids):
    assert np.all(ids>=0) and int(ids.max())<N
    cl,sl=table(n,1,8192);ch,sh=table(n,8192,int(ids.max())//8192+1)
    r=ids%8192; h=ids//8192
    c=[];s=[]
    for i,j in zip(r,h):
        a,b,e,f=map(int,(cl[i],sl[i],ch[j],sh[j]))
        c.append((a*e-b*f)*G//(D*D));s.append((a*f+b*e)*G//(D*D))
    return np.array(c,dtype=np.int64),np.array(s,dtype=np.int64)
# 2/pi directed constants, and kappa directed floor/ceil.
kl=636619772;ku=636619773
assert F(kl,G)<2/pi_hi<=2/pi_lo<F(ku,G)
def ci(x,y):return -((-x)//y)
def mul(lo,hi,a,b):
    # all input grids G; check actual range before int64 arithmetic.
    assert max(_bound(lo),_bound(hi))*max(_bound(a),_bound(b))<2**63
    v=[lo*a,lo*b,hi*a,hi*b]
    return np.minimum.reduce(v)//G,ci(np.maximum.reduce(v),G)
PHASE_CACHE={}
CACHED_IDS=None
def prepare(ids):
    global CACHED_IDS,PHASE_CACHE
    CACHED_IDS=np.unique(ids)
    PHASE_CACHE={n:phases(n,CACHED_IDS) for n in p.pp}

def signed_interval(j,k,parity):
    assert np.all(j>0) and np.all(k>0) and np.all(j%2==parity) and np.all(k%2==parity)
    ids=np.union1d(j,k) if CACHED_IDS is None else CACHED_IDS
    ij=np.searchsorted(ids,j);ik=np.searchsorted(ids,k)
    assert np.array_equal(ids[ij],j) and np.array_equal(ids[ik],k)
    dif=j[:,None]-k[None,:]; su=j[:,None]+k[None,:]
    # sin(2 omega differences/sums) and cos: indices even.
    sn=lambda x:(x%8==2).astype(np.int64)-(x%8==6).astype(np.int64)
    co=lambda x:(x%8==0).astype(np.int64)-(x%8==4).astype(np.int64)
    sd,cd,ss,cs=sn(dif),co(dif),sn(su),co(su)
    lo=np.zeros(dif.shape,dtype=np.int64);hi=lo.copy()
    for n,base in sorted(p.pp.items()):
        c,s=phases(n,ids) if CACHED_IDS is None else PHASE_CACHE[n];cj=c[ij,None];ck=c[None,ik];sj=s[ij,None];sk=s[None,ik]
        # sin(2diff + omega_k s) - sin(-2diff + omega_j s)
        nd=sd*(ck+cj)+cd*(sk-sj)
        # sin(2sum - omega_k s) - sin(-2sum + omega_j s)
        ns=ss*(ck+cj)-cs*(sk+sj)
        def term(v,d):
            sg=np.where(d<0,-1,1);v=v*sg;den=np.maximum(abs(d),1)
            l,u=mul(v-8,v+8,np.array(kl),np.array(ku));return l//den,ci(u,den)
        l,u=term(nd,dif);ll,uu=term(ns,su)
        if parity:ll,uu=-uu,-ll
        sl,sh=p.logn(n);lenlo=int((4-sh)*G//1);lenhi=int(-(-(4-sl)*G//1))
        dl,du=mul(cj-4,cj+4,np.array(lenlo),np.array(lenhi));dl=dl//4;du=ci(du,4)
        l=np.where(dif==0,dl,l)+ll;u=np.where(dif==0,du,u)+uu
        al,ah=p.logn(base);root=isqrt(n*10**40)
        wl=int(al*10**20*G/(root+1)//1);wh=int(-(-ah*10**20*G/root//1))
        l,u=mul(l,u,np.array(wl),np.array(wh));_check(lo,l);_check(hi,u);lo+=l;hi+=u
    assert np.all(lo<=hi)
    return lo,hi

def slack_cross(j,w,k,p,v=None):
    # weighted left <sqrt(w)u_j,(lambda-A)u_k/4>, right unweighted.
    # distinct or coincident modes. Directed intervals on 1e9 grid.
    dif=j[:,None]-k[None,:];su=j[:,None]+k[None,:]
    sn=lambda x:(x%8==2).astype(np.int64)-(x%8==6).astype(np.int64)
    def term(v,d):
        v=v*np.where(d<0,-1,1);d=np.maximum(abs(d),1)
        return np.minimum(kl*v,ku*v)//d,ci(np.maximum(kl*v,ku*v),d)
    l,h=term(sn(dif),dif);a,b=term((-1)**p*sn(su),su)
    l+=a+(dif==0)*(G//2);h+=b+(dif==0)*(G//2)
    # lambda=399/50 exact
    _product(l,399);_product(h,399);l=l*399//50;h=ci(h*399,50)
    al,ah=signed_interval(j,k,p);_check(l,ah);_check(h,al);l=(l-ah)//4;h=ci(h-al,4)
    rr=np.array([isqrt(int(v)*G*G//10**8) for v in w],dtype=np.int64)[:,None]
    assert np.all(rr>0) and all(int(r)**2*10**8<=int(x)*G*G<(int(r)+1)**2*10**8 for r,x in zip(rr[:,0],w))
    def scl(a,b,upper):
        qa,ra=a//G,a%G;qb,rb=b//G,b%G
        assert _bound(a)<100*G and _bound(b)<100*G
        assert (100*100+200+1)*G<2**63 and G*G<2**63
        return qa*qb*G+qa*rb+qb*ra+(ci(ra*rb,G) if upper else ra*rb//G)
    l,h=scl(l,np.where(l>=0,rr,rr+1),False),scl(h,np.where(h>=0,rr+1,rr),True)
    if v is not None:
        r2=np.array([isqrt(int(vv)*G*G//10**8) for vv in v],dtype=np.int64)[None,:]
        assert all(int(r)**2*10**8<=int(x)*G*G<(int(r)+1)**2*10**8 for r,x in zip(r2[0],v))
        # Split both integer factors at base G; exact directed products even
        # when the unsplit product is outside signed int64.
        l=scl(l,np.where(l>=0,r2,r2+1),False)
        h=scl(h,np.where(h>=0,r2+1,r2),True)
    assert max(int(np.max(abs(l))),int(np.max(abs(h))))*SAX<2**63
    lo=l*SAX//G;hi=ci(h*SAX,G);_check(lo,hi);mid=(lo+hi)//2
    _check(mid,lo);_check(hi,mid)
    er=np.maximum(mid-lo,hi-mid)
    assert np.all(lo<=hi) and int(er.max())*max(er.shape)<2**63
    return mid,er.sum(axis=1,dtype=np.int64),er.sum(axis=0,dtype=np.int64)
