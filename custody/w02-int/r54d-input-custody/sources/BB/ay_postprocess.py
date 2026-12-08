#!/usr/bin/env python3
# Postprocess a checkpoint from ay_refined.py; checkpoint is a trusted enclosed input only if that builder completed.
from pathlib import Path
exec(Path('au_exterior.py').read_text().split('counts=[]\nimport sys')[0])
import sys,os
S=2**26;SA=2**25;p=int(sys.argv[1]); c=np.load(f'ay_metric_input_{p}.npz');M=c['M'];eta=F(str(c['eta']));Lmat=c['Lmat'];el=F(str(c['el']));Dmat=c['Dmat'];ed=F(str(c['ed']));carr=c['carr'];m=len(M)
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
print('AY refined trial norm',float(nz),flush=True)
F1=split_dot(Lmat.T,Zi)//Zs
F2=split_dot(Dmat,Zi)//Zs
F3=split_dot(Zi.T,F2)//Zs
F3=(F3+F3.T)//2
# Directed products and symmetric rounding, uniform Frobenius rounding bound.
eprod=2*F(m,SA)+nz*F(ceilroot(len(carr)*m),SA)+2*F(m,SA)
egain=2*nz*el+nz*nz*ed+eprod
gain=F1+F1.T-F3
assert np.array_equal(gain,gain.T) and 16*int(np.max(abs(gain)))<2**63
M-=16*gain//35
eta+=F(8,35)*egain+F(m,S)
print('AY metric trial error',float(eta),'Z norm',float(nz),'L error',float(el),'D error',float(ed),'gain error',float(egain),flush=True)
del gain,Lmat,Dmat,Zi,F1,F2,F3
assert np.array_equal(M,M.T)

ev,V=eigh(M.astype(float)/S,driver='evd',check_finite=False)
keep=ev<=float(F(997,1000)-eta-F(2,1000));ev=ev[keep];V=V[:,keep];dim=len(ev)
print('AY proposal dimension',dim,'max eigenvalue',ev[-1],flush=True)
Qs=2**23;Q=np.rint(V*Qs).astype(np.int64);lam=np.rint(ev*S).astype(np.int64);del V
gram=split_dot(Q.T,Q);gram.flat[::dim+1]-=Qs*Qs
delta=F(norm_bound(gram),Qs*Qs);del gram
res=split_dot(M,Q)-Q*lam;eps=F(norm_bound(res),S*Qs);del res
L=F(int(max(abs(lam))),S);assert delta<1
beta=(1+delta)*(L+eps+eta)/(1-delta)
print('AY beta',beta,float(beta),'delta',float(delta),'eps',float(eps),flush=True)
assert beta<F(997,1000)
count=m-dim+(1 if p==0 else 0)
print('AY PASS parity',p,'joint absorbed dimension',dim,'constraints',count,flush=True)
