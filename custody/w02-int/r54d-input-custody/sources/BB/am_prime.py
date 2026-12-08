#!/usr/bin/env python3
"""AM: exact fixed-cell weighted Schur bound. No floating point in certificate."""
from fractions import Fraction as F
from math import isqrt
import numpy as np
M=16384; W=10**9; H=10**8

def logsmall(q):
    z=(q-1)/(q+1); t=z; s=F(0)
    for j in range(45):s+=2*t/(2*j+1);t*=z*z
    return s,s+2*t/(91*(1-z*z))

def logn(n):
    k=n.bit_length()-1; a,b=logsmall(F(n,2**k));c,d=logsmall(F(2));return a+k*c,b+k*d
pp={}
for p in range(2,55):
    if all(p%d for d in range(2,isqrt(p)+1)):
        n=p
        while n<=54:pp[n]=p;n*=p
assert sorted(pp)==[2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,37,41,43,47,49,53]
shifts=[]
for n,p in sorted(pp.items()):
    a,b=logn(n);j=a*M//4;assert b*M/4<j+1 and a*M/4>j
    c,d=logn(p);root=isqrt(n*10**40);u=-((-d*10**20*W/root)//1)
    assert 0<u< W
    shifts.extend(((j,u),(-j-1,u)))
assert len(shifts)==48
idx=np.arange(M,dtype=np.int64)
a=np.array([np.where((idx+j>=0)&(idx+j<M),idx+j+1,0) for j,w in shifts]);b=np.array([np.where((idx+j+1>=0)&(idx+j+1<M),idx+j+2,0) for j,w in shifts]);w=np.array([w for j,w in shifts],dtype=np.int64)[:,None]
# h always in [1,H]; products and sums fit signed int64: 48*W*H < 2^63.
assert 48*W*H<2**63
h=np.full(M,H,dtype=np.int64)
for _ in range(80):
    v=np.r_[np.int64(0),h];s=np.sum(w*np.maximum(v[a],v[b]),axis=0)
    # Use Python integer normalization (potential product exceeds int64).
    peak=int(s.max()); h=np.array([max(1,int(x)*H//peak) for x in s],dtype=np.int64)
# Independent verifier uses unbounded Python integers, no NumPy arithmetic.
h=[int(x) for x in h];assert min(h)>0 and max(h)<=H
v=lambda i:h[i] if 0<=i<M else 0
num=[sum(u*max(v(i+j),v(i+j+1)) for j,u in shifts) for i in range(M)]
lam=F(399,50)
assert all(x*lam.denominator<lam.numerator*W*y for x,y in zip(num,h))
print('AM PASS: 16384 cells, 48 signed translations, exact upper ||A|| < 399/50 = 7.98')
print('min h',min(h),'max h',max(h),'max ratio (diagnostic)',float(max(F(x,W*y) for x,y in zip(num,h))))
