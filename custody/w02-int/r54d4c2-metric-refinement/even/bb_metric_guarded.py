#!/usr/bin/env python3
"""BB exact piecewise metric. Input optional npy array of positive same-parity carrier IDs."""
import sys
from functools import lru_cache
from fractions import Fraction as F
from math import isqrt
import numpy as np
import ax_arithmetic as ar
G=10**9
def _bound(x):
    return max(abs(int(np.min(x))),abs(int(np.max(x))))
def _check(*xs):
    assert sum(_bound(x) for x in xs)<2**63
def _product(x,y):
    assert _bound(x)*_bound(y)<2**63
def _rows(x):
    assert _bound(x)*x.shape[-1]<2**63

ar.p.logn=lru_cache(None)(ar.p.logn)
def interval(l,h):return np.int64(l*G//1),np.int64(-(-h*G//1))
def I(x):return interval(F(x),F(x))
def add(a,b):
    _check(a[0],b[0]);_check(a[1],b[1]);return a[0]+b[0],a[1]+b[1]
def neg(a):
    _check(a[0]);_check(a[1]);return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def div(a,k):
    assert np.all(k>0);return a[0]//k,-((-a[1])//k)
def prod(a,b,up):
    assert _bound(a)<64*G and _bound(b)<64*G
    assert (64*64+128+1)*G<2**63 and G*G<2**63
    qa,ra=a//G,a%G;qb,rb=b//G,b%G
    return qa*qb*G+qa*rb+qb*ra+(-((-ra*rb)//G) if up else ra*rb//G)
def mul(a,b):return np.minimum.reduce([prod(x,y,False) for x in a for y in b]),np.maximum.reduce([prod(x,y,True) for x in a for y in b])
def scale(a,k):return mul(a,I(k))
def outer(a,b):return mul(tuple(x[:,None] for x in a),tuple(x[None,:] for x in b))
def zeros(s):return np.zeros(s,np.int64),np.zeros(s,np.int64)
def sym(a):return np.minimum(a[0],a[0].T),np.maximum(a[1],a[1].T)
def rowlower(a):
    lo,hi=a;ab=np.maximum(abs(lo),abs(hi));np.fill_diagonal(ab,0)
    _rows(ab);_check(np.diag(lo),ab.sum(1,dtype=np.int64))
    return int(np.min(np.diag(lo)-ab.sum(1,dtype=np.int64)))
def rowupper(a):
    _rows(a[0]);_rows(a[1]);return int(np.max(np.maximum(abs(a[0]),abs(a[1])).sum(1,dtype=np.int64)))
def evaluate(j):
    j=np.asarray(j,np.int64);r=len(j);assert r<=2048 and r>0 and np.all(j>0) and np.all(j%2==j[0]%2) and len(np.unique(j))==r and 2*int(j.max())<ar.N
    p=int(j[0]%2);dif=j[:,None]-j[None,:];su=j[:,None]+j[None,:]
    ids=np.unique(np.r_[j,abs(dif).ravel(),su.ravel()]);ij=np.searchsorted(ids,j);idif=np.searchsorted(ids,abs(dif));isu=np.searchsorted(ids,su)
    endpoints=[];phase={1:(np.full(len(ids),G,np.int64),np.zeros(len(ids),np.int64))};weights={}
    for n,base in ar.p.pp.items():
        phase[n]=ar.phases(n,ids);assert all(_bound(x)<=G+4 for x in phase[n]);a,b=ar.p.logn(base);rt=isqrt(n*10**40);weights[n]=interval(a*10**20/(rt+1),b*10**20/rt)
    for n in [1,*ar.p.pp]:
        l,h=ar.p.logn(n);endpoints.extend([(2-h,2-l,1,n),(l-2,h-2,-1,n)])
    endpoints.sort(key=lambda e:e[0]);assert all(a[1]<b[0] for a,b in zip(endpoints,endpoints[1:]))
    pos={(s,n):i for i,(_,_,s,n) in enumerate(endpoints)};assert pos[-1,1]==0 and pos[1,1]==len(endpoints)-1
    def ep(e,ind,m):
        _,_,s,n=e;c,q=(v[ind] for v in phase[n]);err=0 if n==1 else 4
        sn=(m%8==2).astype(np.int64)-(m%8==6).astype(np.int64);co=(m%8==0).astype(np.int64)-(m%8==4).astype(np.int64)
        assert np.all(m%2==0);sv=s*(sn*c-co*q);cv=co*c+sn*q
        return (sv-err,sv+err),(cv-err,cv+err)
    def ints(a,b,ind,m):
        sa,ca=ep(a,ind,abs(m));sb,cb=ep(b,ind,abs(m));den=np.maximum(abs(m),1);inv=interval(8/ar.pi_hi,8/ar.pi_lo)
        ic=div(mul(sub(sb,sa),inv),den);si=div(mul(sub(ca,cb),inv),den);si=(np.where(m<0,-si[1],si[0]),np.where(m<0,-si[0],si[1]))
        length=interval(b[0]-a[1],b[1]-a[0]);return tuple(np.where(m==0,l,x) for l,x in zip(length,ic)),tuple(np.where(m==0,0,x) for x in si)
    Q=zeros((r,r));D=zeros((r,r))
    for i,(a,b) in enumerate(zip(endpoints,endpoints[1:])):
        cc=zeros((r,));ss=zeros((r,));base=I(F(399,400))
        if p:ss=add(ss,base)
        else:cc=add(cc,base)
        for n in ar.p.pp:
            c,s=phase[n];ci=(c[ij]-4,c[ij]+4);si=(s[ij]-4,s[ij]+4);wt=scale(weights[n],F(1,8))
            for shift in (1,-1):
                active=i<pos[1,n] if shift==1 else i>=pos[-1,n]
                if not active:continue
                if p:cc=sub(cc,mul(wt,si if shift==1 else neg(si)));ss=sub(ss,mul(wt,ci))
                else:cc=sub(cc,mul(wt,ci));ss=add(ss,mul(wt,si if shift==1 else neg(si)))
        cd,sd=ints(a,b,idif,dif);cs,ssum=ints(a,b,isu,su)
        ccint=div(add(cd,cs),2);ssint=div(sub(cd,cs),2);scint=div(add(sd,ssum),2);csint=div(sub(ssum,sd),2)
        for x,y,v in [(cc,cc,ccint),(ss,ss,ssint),(ss,cc,scint),(cc,ss,csint)]:Q=add(Q,mul(outer(x,y),v))
        if p:D=add(D,scale(add(mul(tuple(x[None,:] for x in cc),scint),mul(tuple(x[None,:] for x in ss),ssint)),F(1,2)))
        else:D=add(D,scale(add(mul(tuple(x[None,:] for x in cc),ccint),mul(tuple(x[None,:] for x in ss),csint)),F(1,2)))
    rawD,rawQ=D,Q
    rawK=add(scale(rawD,F(1,21)),scale(rawQ,F(8,35)))
    D,Q=sym(D),sym(Q);K=add(scale(D,F(1,21)),scale(Q,F(8,35)))
    base=640 if p else 832
    def refine(hull,raw):
        lo=np.maximum(raw[0],raw[0].T);hi=np.minimum(raw[1],raw[1].T)
        lo[:base,:base]=hull[0][:base,:base];hi[:base,:base]=hull[1][:base,:base]
        assert np.all(lo<=hi) and np.array_equal(lo,lo.T) and np.array_equal(hi,hi.T)
        return lo,hi
    D,Q,K=refine(D,rawD),refine(Q,rawQ),refine(K,rawK)
    ar.prepare(j);d,er,ec=ar.slack_cross(j,np.full(r,10**8,np.int64),j,p,np.full(r,10**8,np.int64));e=np.minimum(er[:,None],ec[None,:]);S=ar.SAX
    _product(D[0],S);_product(D[1],S);_check(d,e);_product(d+e,G);_product(d-e,G)
    _check(K[1],K[0]);_rows(K[1]-K[0])
    assert np.all(D[0]*S<=(d+e)*G) and np.all(D[1]*S>=(d-e)*G)
    print('BB metric PASS parity',p,'carriers',r,'cells',len(endpoints)-1,'max full row interval width',F(int(np.max((K[1]-K[0]).sum(1,dtype=np.int64))),G),flush=True)
    print('BB independent AX cross enclosure overlap PASS entries',r*r,flush=True)
    print('BB D upper',F(rowupper(D),G),'Q upper',F(rowupper(Q),G),'K/c upper',F(rowupper(K),G),'D-K/c lower',F(rowlower(sub(D,K)),G),flush=True)
    for a in (F(1,2),F(3,5),F(7,10),F(4,5),F(9,10),F(1)):
        g=rowlower(sub(scale(D,a),K));print('BB relative test',a,'Gershgorin lower',F(g,G),'PASS' if g>=0 else 'not certified',flush=True)
    np.savez(f'bb_metric_{p}.npz',j=j,Dlo=D[0],Dhi=D[1],Qlo=Q[0],Qhi=Q[1],Klo=K[0],Khi=K[1],scale=G)
if __name__=='__main__':
    if len(sys.argv)>1:evaluate(np.load(sys.argv[1]))
    else:
        z=np.load('aq_deficits.npz');low=np.load('aw_low_bounds.npz')['d']
        for p in (0,1):
            l=np.arange(2-p,1024,2,dtype=np.int64);l=l[2*low[l]<10**8];h=z[f'j{p}'];h=h[h>10000]
            j=np.unique(np.r_[l[np.linspace(0,len(l)-1,16,dtype=int)],h[np.linspace(0,len(h)-1,48,dtype=int)]])
            evaluate(j)
