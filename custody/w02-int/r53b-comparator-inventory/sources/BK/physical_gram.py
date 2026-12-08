"""Certify physical pole-projected representer Gram from compact BK basis.
Run in BI parity dir; archived AZ/BD M is separately hash-verified.
All products inherit the exact binary64 integer-dot model.
"""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import hashlib,sys
import numpy as np
from scipy.linalg import eigh
p=int(sys.argv[1]);root=Path(__file__).resolve().parent;par=['even','odd'][p];out=root/par
exec(Path('ar_signed.py').read_text().split('counts=[]')[0])
S=2**26
parent=root.parent/('cr_int_t1d_bc' if p else 'cr_int_t1d_bd')
manifest=parent/('az_derived_sha256.txt' if p else 'bd_derived_sha256.txt')
hashes={n:h for h,n in (x.split() for x in manifest.read_text().splitlines())}
with (parent/'az_M.npy').open('rb') as f: assert hashlib.file_digest(f,'sha256').hexdigest()==hashes['az_M.npy']
M=np.load(parent/'az_M.npy',mmap_mode='r');eta=F((parent/'az_M.err').read_text())
# M.err in archived builder log is an accepted directed bound; check exact log value.
assert eta==([F(2711,67108864),F(1291,16777216)][p])
a=np.load(out/'exceptional.npz');E=a['E'].astype(np.int64);U=int(a['scale']);de=F(str(a['dE']));nE=1+de
v=np.load(out/'pole.npz');m,d=E.shape
assert m==len(M)+(p==0) and d==[121,119][p]
def cr(x):return isqrt(x)+(isqrt(x)**2<x)
def sd(A,B):
    if square_bound(A,1)*square_bound(B,0)<2**106:return exact_dot(A,B)
    rad=2**13;hi=exact_dot(A//rad,B);lo=exact_dot(A%rad,B)
    assert int(np.max(abs(hi)))*rad+int(np.max(abs(lo)))<2**63
    return hi*rad+lo
# Assemble the physical unprojected Gram with the constant (not the BJ trial cross).
if not p:
    a0lo=F(str(v['a0lo']));a0hi=F(str(v['a0hi']));a0=int(a0lo*S)
    f=v['constT'];ef=F(str(v['constTerr']));nf=F(cr(sum(int(x)**2 for x in f)),S)
    assert int(np.max(abs(f)))*a0<2**63
    h=f*a0//S;eh=a0hi*ef+max(abs(F(a0,S)-a0lo),abs(F(a0,S)-a0hi))*nf+F(cr(len(f)),S)
    diag=F(str(v['b0']))/2;dd=int(diag*S)
    A=np.empty((m,m),dtype=np.int64);A[:-1,:-1]=M;A[:-1,-1]=h;A[-1,:-1]=h;A[-1,-1]=dd
    eta+=eh+abs(diag-F(dd,S));del M;M=A
# Compress M to small Gram grid, floor each product and symmetrize.
ME=np.empty((m,d),np.int64)
for i in range(0,m,256):ME[i:i+256]=sd(M[i:i+256].astype(np.int64),E)//U
K=sd(E.T,ME)//U;K=(K+K.T)//2
err=nE*nE*eta+nE*F(cr(m*d),S)+F(2*d,S)
# Project off g: compress pole vector first, then subtract rank one.
g=v['poleT'];eg=F(str(v['poleTerr']))
if not p:
    l=F(str(v['s0lo']));h=F(str(v['s0hi']));s=int(l*S);g=np.r_[g,s];eg+=max(abs(F(s,S)-l),abs(F(s,S)-h))
pg=sd(E.T,g[:,None]).ravel()//U;ep=nE*eg+F(cr(d),S)
npole=F(cr(sum(int(x)**2 for x in pg)),S);glo=F(str(v['gnormlo']));ghi=F(str(v['gnormhi']))
coef=F(int(S/ghi),S);co=int(coef*S)
assert co<=S and int(np.max(abs(pg)))**2<2**63
q=(pg[:,None]*pg[None,:])//S;assert int(np.max(abs(q)))*co<2**63
K-=q*co//S
err+=coef*(2*npole*ep+ep*ep)+(1/glo-coef)*(npole+ep)**2+F(2*d,S)
assert np.array_equal(K,K.T)
# Certified lower and upper from rational Gershgorin; if not enough, use an exact
# congruence via a proposed orthogonal eigenbasis (dimension <=121).
ev,V=eigh(K.astype(float)/S,check_finite=False);print('BK physical Gram proposed eig range',ev[0],ev[-1],flush=True)
Q=np.rint(V*U).astype(np.int64);lam=np.rint(ev*S).astype(np.int64)
G=sd(Q.T,Q);G.flat[::d+1]-=U*U;delta=F(norm_bound(G),U*U);assert delta<1
res=sd(K,Q)-Q*lam;eps=F(norm_bound(res),S*U)
# Q is invertible. Q^T K Q = (I+G) Lambda + Q^T residual.
L=F(int(max(abs(lam))),S);l=F(int(lam.min()),S)
low=(l-delta*L-(1+delta)*eps)/(1+delta)-err
high=(L+delta*L+(1+delta)*eps)/(1-delta)+err
print('BK physical Gram enclosure error',err,float(err),'delta',delta,'eps',eps,flush=True)
print('BK physical Gram lower',low,float(low),'upper',high,float(high),flush=True)
assert low>0
np.savez_compressed(out/'physical_gram.npz',K=K,scale=S,error=str(err),lower=str(low),upper=str(high),pole_compressed=pg,pole_error=str(ep))
print('BK physical independent representers PASS',par,d,flush=True)
