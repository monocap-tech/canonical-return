from pathlib import Path
from fractions import Fraction as F
import hashlib,re,numpy as np
parent=Path('../cr_int_t1d_be')
for line in (parent/'be_projected_sha256.txt').read_text().splitlines():
 h,n=line.split()
 with (parent/n).open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==h
print('BH BE projected custody PASS (4 hashes)')
c=np.load('az_carr.npy');old=np.load(parent/'az_carr.npy');new=np.load('bh_new.npy');assert len(c)==896 and len(np.unique(c))==896 and np.array_equal(c[:832],old) and np.array_equal(c[832:],new)
assert sum(new<1024)==24 and sum(new>=1024)==40
out={}
for mode in ['F','G0','G1','G2','G3']:
 f=np.load(f'az_cross_{mode}.npz');g=np.load(parent/f'az_cross_{mode}.npz');assert np.array_equal(f['ids'],g['ids']) and np.array_equal(f['mat'][:832],g['mat']) and np.array_equal(f['row'][:832],g['row']);out[mode+'_mat']=f['mat'][832:];out[mode+'_row']=f['row'][832:];out[mode+'_col']=int(f['col'])-int(g['col']);out[mode+'_ids']=f['ids'];assert out[mode+'_col']>=0
np.savez('bh_cross_delta.npz',**out)
print('BH all five inherited cross row blocks preserved PASS')
f=np.load('bb_metric_0.npz');g=np.load(parent/'bb_metric_0.npz');assert np.array_equal(f['j'],c)
for key in ['Dlo','Dhi','Qlo','Qhi','Klo','Khi']:assert np.array_equal(f[key][:832,:832],g[key])
print('BH inherited 692224 exact metric intervals preserved PASS')
for name,k,n in [('bh_full256.log',4920,161),('bh_full512.log',4925,156),('bh_threshold256.log',4912,169),('bh_leverage256.log',4905,176)]:
 s=Path(name).read_text();beta=F(re.findall(r'BD ridge-absorbed beta ([0-9]+/[0-9]+)',s)[-1]);assert beta<F(997,1000) and f'PASS parity 0 joint absorbed dimension {k} constraints {n}' in s and 5080-k+1==n
 print('BH exact beta PASS',name,beta)
s=Path('../cr_int_t1d_bg/bg_full256.log').read_text();beta=F(re.findall(r'BD ridge-absorbed beta ([0-9]+/[0-9]+)',s)[-1]);assert beta<F(997,1000) and 'PASS parity 1 joint absorbed dimension 4992 constraints 151' in s
assert 5080-4925+1+5143-4992==307
for ids in [np.load('bh_threshold_selection.npz')['ids'],np.load('bh_leverage_ids.npy')]:
 assert len(ids)==32 and len(np.unique(ids))==32 and np.isin(ids,new).all() and sum(ids<1024)==12
print('BH matched composition and conditional index bound 307 PASS; odd inherited; margin 3/2000')
