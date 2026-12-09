from pathlib import Path
import os
exec(Path('au_exterior.py').read_text().split('counts=[]\nimport sys')[0])
from scipy.linalg import solve,eigh
import hashlib
S=2**26; old=Path(os.environ.get('BI_PARENT','/mnt/data/cr_int_t1d_bg')); f=old/'bb_metric_input.npz'
h=hashlib.sha256()
with f.open('rb') as fp:
 for b in iter(lambda:fp.read(2**20),b''):h.update(b)
assert h.hexdigest()=='36b00eb588d66c7fb94b74260ef3472bd553464652297a24df72487cda34dff1'
c=np.load(f);M=c['M'].astype(float)/S;L=c['Lmat'].astype(float)/S;D=c['Dmat'].astype(float)/S;carr=c['carr'];D.flat[::len(D)+1]+=1/512
Z=solve(D,L,assume_a='pos',check_finite=False);M-=8/35*(L.T@Z);M=(M+M.T)/2
v,Q=eigh(M,subset_by_value=(.985,np.inf),check_finite=False);print('proposal exceptional eigenvalues',len(v),v[0],v[-1],flush=True)
low=np.load('aw_low_bounds.npz')['d'];pl=np.arange(1,1024,2,dtype=np.int64);j=np.r_[pl[2*low[pl]<W],z['j1']];assert len(j)==len(M)
weights=1/(1+((v-.99)/.05)**2);score=(Q*Q)@weights;avail=~np.isin(j,carr)
new=[]
for mask,num in ((j<1024,24),(j>=1024,40)):
 ids=np.flatnonzero(avail&mask);new.extend(j[ids[np.argsort(score[ids])[-num:]]])
new=np.sort(np.array(new));assert len(new)==64 and not np.intersect1d(new,carr).size
np.save('bi_near.npy',Q);np.save('bi_new.npy',new);np.save('az_carr.npy',np.r_[carr,new]);print('BE carrier proposal',len(carr),len(new),flush=True)
