#!/usr/bin/env python3
"""AR: exact integer checks of a proposed signed support-Gram subspace.
Requires AQ's independently certified deficit arrays. BLAS is used for integer
matrix products in binary64, with a checked absolute dot-product bound <2^53.
Assumes ordinary IEEE binary64 arithmetic for those products (no reduced precision).
"""
from fractions import Fraction as F
from math import isqrt
import numpy as np
from scipy.linalg import eigh
S=2**24; D=10**9; R=10**8; W=10**8
z=np.load('aq_deficits.npz')
# Machin: even truncation lower, odd truncation upper.
def atan(x,n):return sum(((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(n)),F())
plo=16*atan(F(1,5),16)-4*atan(F(1,239),17)
phi=16*atan(F(1,5),17)-4*atan(F(1,239),16)
kl=636619772; ku=636619773
assert F(kl,D)<2/phi<2/plo<F(ku,D)
def ceildiv(x,y):return -((-x)//y)
def norm_bound(A):
    # exact induced norm bound, using maximum absolute row and column sums.
    assert int(np.max(np.abs(A)))*max(A.shape)<2**63
    r=int(np.max(np.sum(np.abs(A),axis=1,dtype=np.int64)))
    c=int(np.max(np.sum(np.abs(A),axis=0,dtype=np.int64)))
    v=r*c; return isqrt(v)+(isqrt(v)**2<v)
def square_bound(A, axis):
    # Exact sum of squares, via per-vector max * l1 overflow check first.
    assert int(np.max(np.abs(A)))*max(A.shape)<2**63
    ma=np.max(np.abs(A),axis=axis); su=np.sum(np.abs(A),axis=axis,dtype=np.int64)
    assert all(int(x)*int(y)<2**63 for x,y in zip(ma,su))
    return int(np.max(np.sum(A*A,axis=axis,dtype=np.int64)))
def exact_dot(A,B):
    a=square_bound(A,1); b=square_bound(B,0)
    assert a*b<2**106 # Cauchy on absolute products, all partial sums exact.
    assert int(np.max(np.abs(A)))<2**53 and int(np.max(np.abs(B)))<2**53
    C=A.astype(np.float64)@B.astype(np.float64)
    assert np.all(np.isfinite(C)) and np.all(np.abs(C)<2**53)
    result=C.astype(np.int64); assert np.array_equal(C,result)
    return result

def interval_matrix(j,w,p):
    # positive sqrt(b) endpoints scaled by R, integer square root.
    roots=np.array([isqrt(int(x)*R*R//W) for x in w],dtype=np.int64)
    assert all(int(r)**2*W<=int(x)*R*R<(int(r)+1)**2*W for r,x in zip(roots,w))
    assert (int(roots.max())+1)**2<2**63
    m=len(j); mid=np.empty((m,m),dtype=np.int64); maxerr=0
    for l in range(0,m,128):
        x=j[l:l+128,None]; y=j[None,:]; dif=x-y; su=x+y
        sn=lambda a:(a%8==2).astype(np.int64)-(a%8==6).astype(np.int64)
        # (2/pi) sin/difference and signed sum term; floor/ceil on D grid.
        def term(num,den):
            num=num*np.where(den<0,-1,1); den=np.maximum(abs(den),1)
            return np.minimum(kl*num,ku*num)//den,ceildiv(np.maximum(kl*num,ku*num),den)
        lo,hi=term(sn(dif),dif); a,b=term(((-1)**p)*sn(su),su); lo+=a;hi+=b
        # on the diagonal the difference term is 1/2.
        lo+= (dif==0)*(D//2);hi+=(dif==0)*(D//2)
        assert np.all(lo<=hi) and np.max(abs(lo))<=D and np.max(abs(hi))<=D
        r=roots[l:l+128,None]; rr=roots[None,:]
        pl=(r*rr)//R; pu=ceildiv((r+1)*(rr+1),R)
        assert int(pu.max())*D<2**63
        lower=np.where(lo>=0,lo*pl,lo*pu)//R
        upper=ceildiv(np.where(hi>=0,hi*pu,hi*pl),R)
        assert int(max(np.max(abs(lower)),np.max(abs(upper))))*S<2**63
        # symmetric exact approximate matrix, grid S. Enclose error by row sum.
        ml=(lower*S)//D; mh=ceildiv(upper*S,D); mm=(ml+mh)//2
        mid[l:l+128]=mm
        maxerr=max(maxerr,int(np.max(np.sum(np.maximum(mm-ml,mh-mm),axis=1))))
    assert np.array_equal(mid,mid.T)
    return mid,F(maxerr,S)

counts=[]
for p in (0,1):
    j=z[f'j{p}']; w=z[f'b{p}']; m=len(j)
    assert np.all(j>=1024) and np.all(j%2==p) and np.all(j[1:]>j[:-1]) and np.all(w>0) and np.all(w<100*W)
    M,eta=interval_matrix(j,w,p)
    print('parity',p,'matrix error',eta,float(eta),flush=True)
    # Proposal only: numerical eigenvectors for approximate matrix.
    ev,V=eigh(M.astype(float)/S,driver='evd',check_finite=False); keep=ev<=.997; ev=ev[keep]; V=V[:,keep]
    k=len(ev); print('proposal dimension',k,'max eig',ev[-1],flush=True)
    assert k>0
    Q=np.rint(V*S).astype(np.int64); lam=np.rint(ev*S).astype(np.int64); del V
    assert np.max(np.abs(lam))<S
    # Every dot product and residual is exact at the integer grid.
    gram=exact_dot(Q.T,Q); gram.flat[::k+1]-=S*S
    delta=F(norm_bound(gram),S*S);del gram
    residual=exact_dot(M,Q)-Q*lam
    eps=F(norm_bound(residual),S*S);del residual
    # V^T M V = (I+E) Lambda + V^T residual + true matrix error.
    # ||V|| <= 1+delta; ||Vc||^2 >= (1-delta)||c||^2.
    L=F(int(max(abs(lam))),S); assert delta<1
    bound=(L*(1+delta)+(1+delta)*eps+eta*(1+delta))/(1-delta)
    print('delta',delta,float(delta),'eps',eps,float(eps),'lambda',L,'certified bound',bound,float(bound),flush=True)
    assert bound<F(999,1000)
    count=m-k+512; counts.append(count)
    print('AR PASS parity',p,'constraints',count,'certified low Gram eigenspace dim',k,flush=True)
    # Storing Q is unnecessary for deterministic reproduction; certificate is checked on every run.
    del M,Q
print('AR PASS conditional negative-index bound',sum(counts),counts,'margin >=1/2000',flush=True)
assert sum(counts)<4806
