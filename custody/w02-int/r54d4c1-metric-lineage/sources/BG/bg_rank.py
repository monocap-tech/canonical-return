"""Floating-point proposal only: greedy regularized marginal Schur gain."""
import numpy as np
from scipy.linalg import solve
from fractions import Fraction
from pathlib import Path
S=2**26;c=8/35;r=1/256
f=np.load('bb_metric_input.npz');L=f['Lmat'].astype(float)/S;D=f['Dmat'].astype(float)/S;old=832;Q=np.load('bg_near.npy');assert len(D)==896 and Q.shape==(5143,193)
D.flat[::len(D)+1]+=r
X=solve(D[:old,:old],np.column_stack([L[:old]@Q,D[:old,old:]]),assume_a='pos',check_finite=False)
R=L[old:]@Q-D[old:,:old]@X[:,:Q.shape[1]]
K=D[old:,old:]-D[old:,:old]@X[:,Q.shape[1]:];K=(K+K.T)/2
assert np.linalg.eigvalsh(K)[0]>0
ids=f['carr'][old:];active=np.arange(64);chosen=[];gains=[]
for _ in range(64):
    diag=np.diag(K);assert np.all(diag>0)
    scores=c*np.sum(R*R,axis=1)/diag
    a=int(np.argmax(scores));chosen.append(int(active[a]));gains.append(float(scores[a]));mask=np.arange(len(active))!=a
    if len(active)>1:
        v=K[mask,a];R=R[mask]-v[:,None]*R[a]/diag[a];K=K[np.ix_(mask,mask)]-np.outer(v,v)/diag[a];active=active[mask]
print('BG heuristic greedy marginal trace gains first/last',gains[0],gains[-1], 'first32 sum',sum(gains[:32]),'all64 sum',sum(gains),flush=True)
print('BG greedy first32 IDs',ids[np.array(chosen[:32])].tolist(),flush=True)
np.savez('bg_ranking.npz',ids=ids,order=np.array(chosen),gains=gains)
# Store a new enclosed checkpoint by principal restriction of the full one; inherited norm error bounds remain valid.
idx=np.r_[np.arange(old),old+np.array(chosen[:32])];out={k:f[k] for k in f.files};out['Dmat']=out['Dmat'][np.ix_(idx,idx)];out['Lmat']=out['Lmat'][idx];out['carr']=out['carr'][idx]
np.savez('bg_selected_input.npz',**out)
print('BG 864-carrier principal restriction ready; proposals only',flush=True)
