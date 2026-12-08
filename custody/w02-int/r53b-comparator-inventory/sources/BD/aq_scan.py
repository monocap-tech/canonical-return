#!/usr/bin/env python3
"""AQ: certified all-prime circular deficits at baseline 1/2, adapted from AP."""
from fractions import Fraction as F
from math import factorial,isqrt
import numpy as np
import am_prime as p
import am_high as g
D=10**9; R=8192; N=56_000_000; eps=F(1,2)
pi_lo,pi_hi=g.pil,g.pih
assert pi_lo>3 and pi_hi<F(22,7)
def trig_pair(n,m):
    l,u=p.logn(n); l*=F(m,8); u*=F(m,8)
    k=((l+u)/2+1)//2; l-=2*k;u-=2*k
    a,b=min(l*pi_lo,l*pi_hi,u*pi_lo,u*pi_hi),max(l*pi_lo,l*pi_hi,u*pi_lo,u*pi_hi)
    mid=(a+b)/2; rad=(b-a)/2
    z=F(mid*10**20//1,10**20); rad+=abs(z-mid); assert abs(z)<4
    out=[]
    for odd in [0,1]:
        s=sum(((-1)**k*z**(2*k+odd)/factorial(2*k+odd) for k in range(24)),F())
        err=abs(z)**(48+odd)/factorial(48+odd)+rad
        v=int((s*D+F(1,2))//1)
        assert abs(F(v,D)-s)+err<F(1,D)
        out.append(v)
    return out
# Each factor has Euclidean error <2/D; rounding adds <2/D.
# e_k <= 8k/D for k<=R by induction.
assert 2*8*R<=4*D
assert F(16*R+2,D)+F(8*R,D)**2<F(1,4000)
assert (N-1)//R<R

def table(n,m,length):
    a,b=trig_pair(n,m); c,s=D,0; cc=[];ss=[]
    for k in range(length):
        assert abs(c)<=D+8*R and abs(s)<=D+8*R
        cc.append(c);ss.append(s);c,s=(c*a-s*b)//D,(c*b+s*a)//D
    return np.array(cc,dtype=np.int64),np.array(ss,dtype=np.int64)
weights=[]; tables=[]
for n,base in sorted(p.pp.items()):
    lo,hi=p.logn(base); root=isqrt(n*10**40)
    a=(lo*10**20*D/(root+1))//1; b=-((-hi*10**20*D/root)//1)
    assert 0<a<=b and b-a<=1 and b<D
    weights.append(2*b); tables.append((*table(n,1,R),*table(n,R,(N-1)//R+1)))
assert len(weights)==24 and sum(weights)<25*D
assert 2*(D+8*R)**2 < 2**63
assert 2*D*(D+16*R+100)<2**63
assert 25*D < 2**63
# computed sum floor(w*c/D), phase, weight and floor errors <1/150.
assert F(25,4000)+F(24*3,D)<F(1,150)
slack=-((-D*F(1,150))//1)
T=F(129,4); t=[F(k)+F(1,4) for k in range(32)]
x0=1024*pi_lo/16; assert x0>T
constant=g.mlo+sum(1/a for a in t)+1/(2*T)-g.logq(16*T/pi_lo)[1]-(sum(t)+T/2)/x0**2
assert constant> -g.logq(F(16))[0]-F(1,50)
cgrid=constant*D//1;l2=g.L2[0]*D//1
logtab=np.array([g.logq(F(1024+i,1024))[0]*D//1 for i in range(1024)],dtype=np.int64)
threshold=F(3,5)*F(399,50)+F(2,5)*F(sum(weights),D)+eps
assert g.logq(F(N))[0]+constant>threshold
print('AQ tail cutoff certified',N,'Gamma floor at cutoff',float(g.logq(F(N))[0]+constant),'threshold',float(threshold),flush=True)

# t=1/2. Exact upper normalized deficit b_j=(t-d_lower)_+/t.
# d_lower = (5 gam - 2 v - 3 lambda D)/(5D).
# b upper represented on W grid via directed division.
W=10**8; t=F(1,2); fixed=int(3*F(399,50)*D+5*t*D)
ids=[[],[]]; bs=[[],[]]
assert 5*D//(2*W)==25 and 5*D%(2*W)==0
assert 1000*D<2**63
covered=1024
for k in range(10,N.bit_length()):
    lo=1<<k; hi=min(2*lo,N)
    if lo>=hi: break
    for start in range(lo,hi,262144):
        assert start==covered
        j=np.arange(start,min(start+262144,hi),dtype=np.int64)
        covered=int(j[-1])+1
        low=j%R; high=j//R; val=np.zeros(len(j),dtype=np.int64)
        for w,(cl,sl,ch,sh) in zip(weights,tables):
            c=(cl[low]*ch[high]-sl[low]*sh[high])//D
            val+=(w*c)//D
        v=val+slack
        gam=k*l2+logtab[((j-lo)*1024)//lo]+cgrid
        deficit=2*v+fixed-5*gam
        for parity in (0,1):
            mask=(deficit>0)&(j%2==parity)
            ids[parity].extend(j[mask].tolist())
            bs[parity].extend(((deficit[mask]+24)//25).tolist()) # 5D/(2W)=25
    print('AQ scanned band',k,'positive deficits',list(map(len,ids)),flush=True)
assert covered==N
for parity in (0,1):
    assert all(x>=1024 and x%2==parity for x in ids[parity])
    assert len(ids[parity])==len(set(ids[parity]))
    assert all(0<x<100*W for x in bs[parity])
np.savez('aq_deficits.npz',j0=np.array(ids[0],dtype=np.int64),j1=np.array(ids[1],dtype=np.int64),b0=np.array(bs[0],dtype=np.int64),b1=np.array(bs[1],dtype=np.int64))
print('AQ exact deficit scan complete',list(map(len,ids)),flush=True)
