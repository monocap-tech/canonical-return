#!/usr/bin/env python3
"""BB exact piecewise metric. Input optional npy array of positive same-parity carrier IDs."""
import sys
from functools import lru_cache
from fractions import Fraction as F
from math import isqrt
import numpy as np
import ax_arithmetic as ar
G=10**9
ar.p.logn=lru_cache(None)(ar.p.logn)
def interval(l,h):return np.int64(l*G//1),np.int64(-(-h*G//1))
def I(x):return interval(F(x),F(x))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def div(a,k):
    assert np.all(k>0);return a[0]//k,-((-a[1])//k)
def prod(a,b,up):
    assert np.max(abs(a))<64*G and np.max(abs(b))<64*G
    qa,ra=a//G,a%G;qb,rb=b//G,b%G
    return qa*qb*G+qa*rb+qb*ra+(-((-ra*rb)//G) if up else ra*rb//G)
def mul(a,b):return np.minimum.reduce([prod(x,y,False) for x in a for y in b]),np.maximum.reduce([prod(x,y,True) for x in a for y in b])
def scale(a,k):return mul(a,I(k))
def outer(a,b):return mul(tuple(x[:,None] for x in a),tuple(x[None,:] for x in b))
def zeros(s):return np.zeros(s,np.int64),np.zeros(s,np.int64)
def sym(a):return np.minimum(a[0],a[0].T),np.maximum(a[1],a[1].T)
def rowlower(a):
    lo,hi=a;ab=np.maximum(abs(lo),abs(hi));np.fill_diagonal(ab,0)
    return int(np.min(np.diag(lo)-ab.sum(1,dtype=np.int64)))
def rowupper(a):return int(np.max(np.maximum(abs(a[0]),abs(a[1])).sum(1,dtype=np.int64)))
def evaluate_rect(j,k):
    j=np.asarray(j,np.int64);k=np.asarray(k,np.int64);r=len(j);t=len(k);assert r>0 and t>0 and np.all(j>0) and np.all(k>0) and np.all(j%2==0) and np.all(k%2==0) and int(j.max())+int(k.max())<ar.N
    p=int(j[0]%2);dif=j[:,None]-k[None,:];su=j[:,None]+k[None,:]
    ids=np.unique(np.r_[j,k,abs(dif).ravel(),su.ravel()]);ij=np.searchsorted(ids,np.r_[j,k]);idif=np.searchsorted(ids,abs(dif));isu=np.searchsorted(ids,su)
    endpoints=[];phase={1:(np.full(len(ids),G,np.int64),np.zeros(len(ids),np.int64))};weights={}
    for n,base in ar.p.pp.items():
        phase[n]=ar.phases(n,ids);a,b=ar.p.logn(base);rt=isqrt(n*10**40);weights[n]=interval(a*10**20/(rt+1),b*10**20/rt)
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
    Q=zeros((r,t));D=zeros((r,t))
    for i,(a,b) in enumerate(zip(endpoints,endpoints[1:])):
        cc=zeros((r+t,));ss=zeros((r+t,));base=I(F(399,400))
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
        for x,y,v in [(cc,cc,ccint),(ss,ss,ssint),(ss,cc,scint),(cc,ss,csint)]:Q=add(Q,mul(outer(tuple(z[:r] for z in x),tuple(z[r:] for z in y)),v))
        if p:D=add(D,scale(add(mul(tuple(x[None,r:] for x in cc),scint),mul(tuple(x[None,r:] for x in ss),ssint)),F(1,2)))
        else:D=add(D,scale(add(mul(tuple(x[None,r:] for x in cc),ccint),mul(tuple(x[None,r:] for x in ss),csint)),F(1,2)))
    K=add(scale(D,F(1,21)),scale(Q,F(8,35)))
    ar.prepare(np.union1d(j,k));d,er,ec=ar.slack_cross(j,np.full(r,10**8,np.int64),k,p,np.full(t,10**8,np.int64));e=np.minimum(er[:,None],ec[None,:]);S=ar.SAX
    assert np.all(D[0]*S<=(d+e)*G) and np.all(D[1]*S>=(d-e)*G)
    print('BF rectangular metric PASS',r,t,'overlap entries',r*t,flush=True)
    return D,Q,K

if __name__=='__main__':
    from pathlib import Path
    old=np.load('../../cr_int_t1d_bh/bb_metric_0.npz');j=np.load('az_carr.npy');k=old['j'];assert np.array_equal(j[:len(k)],k) and int(old['scale'])==G
    new=j[len(k):];assert len(k)==896 and len(new)==64
    import sys
    mode=sys.argv[1]
    if mode=='cross':
        d,q,h=evaluate_rect(k,new);d2,q2,h2=evaluate_rect(new,k)
        out={}
        for name,v,w in [('D',d,d2),('Q',q,q2),('K',h,h2)]:
            lo=np.maximum(v[0],w[0].T);hi=np.minimum(v[1],w[1].T);assert np.all(lo<=hi);out[name+'lo']=lo;out[name+'hi']=hi
        np.savez('bi_metric_cross.npz',**out)
    elif mode=='new':
        d,q,h=evaluate_rect(new,new);out={}
        for name,v in [('D',d),('Q',q),('K',h)]:
            lo=np.maximum(v[0],v[0].T);hi=np.minimum(v[1],v[1].T);assert np.all(lo<=hi);out[name+'lo']=lo;out[name+'hi']=hi
        np.savez('bi_metric_new.npz',**out)
    elif mode=='combine':
        cross=np.load('bi_metric_cross.npz');diag=np.load('bi_metric_new.npz');out={}
        for name in ['D','Q','K']:
            for suff in ['lo','hi']:
                key=name+suff;out[key]=np.block([[old[key],cross[key]],[cross[key].T,diag[key]]]);assert np.array_equal(out[key][:896,:896],old[key]);assert np.array_equal(out[key],out[key].T)
            assert np.all(out[name+'lo']<=out[name+'hi'])
        np.savez('bb_metric_0.npz',j=j,scale=G,**out)
        print('BF full metric PASS',len(j),'row width',F(int(np.max((out['Khi']-out['Klo']).sum(1,dtype=np.int64))),G),'inherited 802816 entries; new directed overlap checks',2*896*64+64**2,flush=True)
    else:raise ValueError(mode)
