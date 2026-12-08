#!/usr/bin/env python3
# Postprocess a checkpoint from ay_refined.py; checkpoint is a trusted enclosed input only if that builder completed.
from pathlib import Path
exec(Path('au_exterior.py').read_text().split('counts=[]\nimport sys')[0])
import sys,os
S=2**26;SA=S;p=0; c=np.load('bb_metric_input.npz');M=c['M'];eta=F(str(c['eta']));Lmat=c['Lmat'];el=F(str(c['el']));Dmat=c['Dmat'];ed=F(str(c['ed']));carr=c['carr'];m=len(M)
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
Zi=np.rint(Zv*Zs).astype(np.int64);del Zv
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
exec((Path(__file__).resolve().parents[1]/'pole_update.py').read_text())
ev,V=eigh(M.astype(float)/S,driver='evd',check_finite=False)
keep=ev<=float(F(997,1000)-eta_fixed);ev=ev[keep];V=V[:,keep];dim=len(ev)
print('BB broad proposal dimension',dim,'max eig',ev[-1],flush=True)
Qs=2**23;Q=np.rint(V*Qs).astype(np.int64);lam=np.rint(ev*S).astype(np.int64);del V
gram=split_dot(Q.T,Q);gram.flat[::dim+1]-=Qs*Qs
delta=F(norm_bound(gram),Qs*Qs);del gram
res=split_dot(M,Q)-Q*lam;eps=F(norm_bound(res),S*Qs);del res
assert delta<1
# Z Q on the Zs grid. Frobenius rounding bound is explicit.
ZQ=split_dot(Zi,Q[:m,:])//Qs;del Zi,Q
# Norm of restricted trial from exact small Gram, with rounding included.
def check(k):
    a=ZQ[:,:k];g=split_dot(a,a.T)
    nzq=F(ceilroot(norm_bound(g)),Zs)+F(ceilroot(a.size),Zs)
    L=F(int(max(abs(lam[:k]))),S)
    extra=F(0)
    beta=((1+delta)*(L+eps+eta_fixed)+extra)/(1-delta)
    print('BD ridge-absorbed test',k,'norm',float(nzq),'beta',float(beta),flush=True)
    return beta,nzq
# Test nested proposals. Their Gram/residual bounds are inherited from broad Q.
for k in range(dim,0,-1):
    beta,nzq=check(k)
    if beta<F(997,1000):
        print('BD ridge-absorbed beta',beta,'delta',delta,'eps',eps,'trial norm',nzq,flush=True)
        print('BJ PASS parity 0 joint absorbed dimension',k,'constraints',len(M)-k,flush=True)
        break
else:raise AssertionError('no accepted subspace')
