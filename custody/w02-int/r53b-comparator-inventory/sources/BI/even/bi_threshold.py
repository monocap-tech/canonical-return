"""Numerical proposal only: sequential predicted threshold crossings on the old near subspace."""
import numpy as np
from scipy.linalg import eigh,solve
S=2**26;c=8/35;r=1/512;threshold=.99;old=896
f=np.load('bb_metric_input.npz');L=f['Lmat'].astype(float)/S;D=f['Dmat'].astype(float)/S;M=f['M'].astype(float)/S;Q=np.load('bi_near.npy');assert len(D)==960 and Q.shape[0]==5080
D.flat[::len(D)+1]+=r
X=solve(D[:old,:old],np.column_stack([L[:old]@Q,D[:old,old:]]),assume_a='pos',check_finite=False)
Lq=L[:old]@Q
A=Q.T@(M@Q)-c*Lq.T@X[:,:Q.shape[1]];A=(A+A.T)/2
R=L[old:]@Q-D[old:,:old]@X[:,:Q.shape[1]]
K=D[old:,old:]-D[old:,:old]@X[:,Q.shape[1]:];K=(K+K.T)/2
assert np.linalg.eigvalsh(K)[0]>0
ids=f['carr'][old:];active=np.arange(64);chosen=[];crosses=[];initial=int(np.sum(eigh(A,eigvals_only=True)>threshold))
for i in range(32):
 ev,U=eigh(A,check_finite=False);diag=np.diag(K);assert np.all(diag>0)
 # Rank-one trial on the compressed near space. Secular identity predicts one crossing iff
 # c/d * r*(A-threshold I)^-1 r > 1. Avoid divisions at a near singular shift.
 x=R@U;dist=ev-threshold
 if np.min(abs(dist))>1e-10: sec=c*(x*x)@(1/dist)/diag;cross=sec>1
 else: sec=np.zeros(len(diag));cross=np.zeros(len(diag),dtype=bool)
 # Smooth near-threshold positive-side gain, not total trace. Enforce stratified comparison.
 weights=np.where(dist>0,1/(1+(dist/.05)**2),0.)
 score=c*((x*x)@weights)/diag
 # same 12 low/20 high composition as leverage baseline
 low_count=sum(ids[j]<1024 for j in chosen);high_count=len(chosen)-low_count
 allowed=(ids[active]<1024)&(low_count<12)|(ids[active]>=1024)&(high_count<20)
 a=max(np.flatnonzero(allowed),key=lambda j:(bool(cross[j]),score[j]))
 chosen.append(int(active[a]));crosses.append(bool(cross[a]))
 A-=c*np.outer(R[a],R[a])/diag[a]
 mask=np.arange(len(active))!=a;v=K[mask,a];R=R[mask]-v[:,None]*R[a]/diag[a];K=K[np.ix_(mask,mask)]-np.outer(v,v)/diag[a];active=active[mask]
final=int(np.sum(eigh(A,eigvals_only=True)>threshold));print('heuristic compressed eigenvalue count above .99',initial,final,'predicted crossings',sum(crosses),flush=True)
idx=np.r_[np.arange(old),old+np.array(chosen)];out={k:f[k] for k in f.files};out['Dmat']=out['Dmat'][np.ix_(idx,idx)];out['Lmat']=out['Lmat'][idx];out['carr']=out['carr'][idx];np.savez('bi_threshold_input.npz',**out);np.savez('bi_threshold_selection.npz',ids=ids[chosen],order=chosen,crosses=crosses,threshold=threshold)
print('threshold selected',ids[chosen],flush=True)
