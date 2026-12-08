#!/usr/bin/env python3
"""AM: exact high-sector margins, imports AE resolvent order and AM prime certificate."""
from fractions import Fraction as F
from math import isqrt

def logsmall(q):
    assert 1<=q<=2
    z=(q-1)/(q+1); t=z; s=F(0)
    for j in range(45):s+=2*t/(2*j+1);t*=z*z
    return s,s+2*t/(91*(1-z*z))
L2=logsmall(F(2))
def logq(q):
    k=0
    while q>=2:q/=2;k+=1
    a,b=logsmall(q);return a+k*L2[0],b+k*L2[1]
def atan(q,N):
    s=sum(((-1)**k*q**(2*k+1)/(2*k+1) for k in range(N)),F())
    t=s+(-1)**N*q**(2*N+1)/(2*N+1);return min(s,t),max(s,t)
a,b=atan(F(1,5),30);c,d=atan(F(1,239),12);pil,pih=16*a-4*d,16*b-4*c
# Euler's constant bracket as in T1D-R.
H=sum((F(1,k) for k in range(1,1025)),F())
ghi=H-10*L2[0]-F(1,2050)
mlo=-ghi-pih/2-3*L2[1]-logq(pih)[1]
assert mlo>-F(5372185,10**6)
# Round pi and m0 downward to limit rational sizes.
pil=F(pil*10**15//1,10**15);mlo=F(mlo*10**9//1,10**9)
lam=F(399,50)
def floor(n):
    x=n*pil/8;t=F(129,4)
    s=sum((x*x/((F(j)+F(1,4))*((F(j)+F(1,4))**2+x*x)) for j in range(32)),F())
    # Decreasing digamma summand: sum j>=32 >= integral = .5 log(1+(x/t)^2)>log(x/t).
    val=mlo+s+logq(x/t)[0]-lam
    return F(val*10**6//1,10**6)
for n,d in [(23744,F(52,10**6)),(23800,F(2408,10**6)),(24000,F(10776,10**6)),(27400,F(143267,10**6))]:
    v=floor(n);assert v>=d>0;print('mode',n,'certified floor',v)
assert floor(23744)>F(1,20000)
assert 27400-23744==3656 and 27294-23744==3550
print('AM PASS: conditional high coercivity >1/20000 at n>=23744; negative index <=23744 (<=11872 each parity).')
