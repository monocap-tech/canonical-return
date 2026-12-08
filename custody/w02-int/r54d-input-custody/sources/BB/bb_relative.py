#!/usr/bin/env python3
"""Exact fraction-free positive definiteness on directed metric intervals."""
import numpy as np
from fractions import Fraction as F

def bareiss_pd(a):
    a=[[int(v) for v in row] for row in a];n=len(a);prev=1
    for k in range(n):
        pivot=a[k][k]
        if pivot<=0:return False,k
        for i in range(k+1,n):
            for j in range(i,n):
                num=pivot*a[i][j]-a[i][k]*a[k][j]
                val,rem=divmod(num,prev);assert rem==0
                a[i][j]=a[j][i]=val
        prev=pivot
    return True,n

def check(p):
    a=np.load(f'bb_metric_{p}.npz');r=len(a['j']);Dlo=a['Dlo'];Dhi=a['Dhi'];Klo=a['Klo'];Khi=a['Khi'];g=int(a['scale'])
    assert all(np.array_equal(x,x.T) for x in (Dlo,Dhi,Klo,Khi))
    # exact integer matrix enclosure for numerator*D-denominator*K.
    for b in (F(3,5),F(13,20),F(7,10),F(3,4),F(4,5),F(17,20),F(9,10)):
        lo=b.numerator*Dlo-b.denominator*Khi;hi=b.numerator*Dhi-b.denominator*Klo
        mid=(lo+hi)//2;err=np.maximum(mid-lo,hi-mid);rho=int(err.sum(1).max());mid.flat[::r+1]-=rho
        ok,k=bareiss_pd(mid)
        print('BB exact relative parity',p,'factor',b,'row error',F(rho,g*b.denominator),'PASS' if ok else 'NOT CERTIFIED','pivots',k,flush=True)
        if ok:return b
    raise AssertionError('no relative bound')
if __name__=='__main__':
    for p in (0,1):print('BB exact relative accepted',p,check(p))
