#!/usr/bin/env python3
# Postprocess a checkpoint from ay_refined.py; checkpoint is a trusted enclosed input only if that builder completed.
from pathlib import Path
exec(Path('au_exterior.py').read_text().split('counts=[]\nimport sys')[0])
import sys,os
S=2**26;SA=S;p=1; c=np.load('bb_metric_input.npz');M=c['M'];eta=F(str(c['eta']));Lmat=c['Lmat'];el=F(str(c['el']));Dmat=c['Dmat'];ed=F(str(c['ed']));carr=c['carr'];m=len(M)
def ceilroot(v):return isqrt(v)+(isqrt(v)**2<v)
def split_dot(A,B):
    if square_bound(A,1)*square_bound(B,0)<2**106:return exact_dot(A,B)
    radix=2**13
    hi=exact_dot(A//radix,B); lo=exact_dot(A%radix,B)
    assert int(np.max(abs(hi)))*radix+int(np.max(abs(lo)))<2**63
    return hi*radix+lo
ridge=int(os.environ.get("RIDGE_DENOM","16"));assert SA%ridge==0;Dmat.flat[::len(carr)+1]+=SA//ridge
Zs=2**21
from scipy.linalg import solve
Zv=solve(Dmat.astype(float)/SA,Lmat.astype(float)/SA,assume_a='pos',check_finite=False)
Zround=np.rint(Zv*Zs);assert np.all(np.isfinite(Zround)) and np.max(np.abs(Zround))<2**40
Zi=Zround.astype(np.int64)
print('R56G_CAST Zi int64 abs',max(-int(Zi.min()),int(Zi.max())),flush=True)
del Zround,Zv
zg=split_dot(Zi,Zi.T)
ng=norm_bound(zg);nz=min(F(norm_bound(Zi),Zs),F(ceilroot(ng),Zs));del zg
print('BB refined trial norm',float(nz),flush=True)
F1=split_dot(Lmat.T,Zi)//Zs
F2=split_dot(Dmat,Zi)//Zs
F3=split_dot(Zi.T,F2)//Zs
F3=(F3+F3.T)//2
# Directed products and symmetric rounding, uniform Frobenius rounding bound.
eprod=2*F(m,SA)+nz*F(ceilroot(len(carr)*m),SA)+2*F(m,SA)
egain=2*nz*el+nz*nz*ed+eprod
gain=F1+F1.T-F3
assert np.array_equal(gain,gain.T) and 8*int(np.max(abs(gain)))<2**63
M-=8*gain//35
# Keep enclosure errors separated; apply only on the proposed subspace.
# The positive ridge absorbs both the signed metric and cross-factor errors.
# c(2 el ||x|| ||Zx|| -(ridge_value-ed)||Zx||²) <= c el²/(ridge_value-ed)||x||².
rv=F(1,ridge); assert rv>ed
eta_fixed=eta+F(8,35)*(eprod+el*el/(rv-ed))+F(m,S)
print('BB fixed matrix error',eta_fixed,float(eta_fixed),'global error',float(eta_fixed+F(8,35)*(2*nz*el+nz*nz*ed)),flush=True)
del gain,Lmat,Dmat,F1,F2,F3
assert np.array_equal(M,M.T)
exec(Path('pole_update.py').read_text())

# BK: compact complement via certified principal angles and invariance residual.
from pathlib import Path
out=Path(os.environ['BJ_OUTPUT'])
ev,vec=eigh(M.astype(float)/S,driver='evd',check_finite=False)
k=5024;N=len(ev);Qs=2**23
Qround=np.rint(vec[:,:k]*Qs);assert np.all(np.isfinite(Qround)) and np.max(np.abs(Qround))<2**31
Q=Qround.astype(np.int64);del Qround
print('R56G_CAST Q int64/int32 abs',max(-int(Q.min()),int(Q.max())),flush=True)
E=np.load(os.environ['R435_FROZEN'],allow_pickle=False)['E'].astype(np.int64);assert E.shape==(N,N-k);del vec
lround=np.rint(ev[:k]*S);assert np.all(np.isfinite(lround)) and np.max(np.abs(lround))<2**40
lam=lround.astype(np.int64);del lround
print('R56G_CAST lam int64 abs',max(-int(lam.min()),int(lam.max())),flush=True)
assert E.min()>-(2**31) and E.max()<2**31
np.savez_compressed(out/'terminal-proposal.npz',Q=Q.astype(np.int32),lam=lam,Qs=Qs,S=S,parity=p,k=k)
gram=split_dot(Q.T,Q);gram.flat[::k+1]-=Qs*Qs
delta=F(norm_bound(gram),Qs*Qs);del gram
mq=split_dot(M,Q)
qm=max(-int(Q.min()),int(Q.max()));lm=max(-int(lam.min()),int(lam.max()));dm=max(-int(mq.min()),int(mq.max()))
assert qm*lm+dm<2**63
print('R56G_RESIDUAL_BOUND',qm,lm,dm,qm*lm+dm,flush=True)
res=mq-Q*lam;del mq
eps=F(norm_bound(res),S*Qs);del res
L=F(int(max(abs(lam))),S)
assert delta<1
beta=(1+delta)*(L+eps)/(1-delta)
Eg=split_dot(E.T,E);Eg.flat[::N-k+1]-=Qs*Qs
dE=F(norm_bound(Eg),Qs*Qs);del Eg
cross=F(norm_bound(split_dot(Q.T,E)),Qs*Qs)
assert dE<1
rho=cross/((1-delta)*(1-dE))
assert rho<1
mn=F(norm_bound(M),S)
bound=max(beta,F(0))+2*rho*eps/(1-delta)+mn*rho*rho+eta_fixed
print('BK delta',delta,'dE',dE,'cross',cross,'rho',rho,'eps',eps,'central norm',mn,flush=True)
print('BK compact certificate beta',bound,float(bound),'constraints',N-k,flush=True)
assert bound<F(997,1000)
np.savez_compressed(out/'exceptional-replay.npz',E=E.astype(np.int32),scale=Qs,parity=1,k=k,beta=str(bound),rho=str(rho),delta=str(delta),dE=str(dE),cross=str(cross),eps=str(eps),central_norm=str(mn),eta=str(eta_fixed))
print('BK compact exceptional PASS',N-k,flush=True)
