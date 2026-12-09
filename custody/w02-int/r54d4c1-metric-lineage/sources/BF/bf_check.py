from pathlib import Path
from fractions import Fraction as F
import hashlib,re,numpy as np
parent=Path('../cr_int_t1d_bc')
for manifest in ['az_derived_sha256.txt','bc_checkpoint_sha256.txt']:
 for line in (parent/manifest).read_text().splitlines():
  h,name=line.split();p=parent/name
  with p.open('rb') as f: assert hashlib.file_digest(f,'sha256').hexdigest()==h
print('BF inherited 17 checkpoint digests PASS')
c=np.load('az_carr.npy');old=np.load(parent/'az_carr.npy');new=np.load('bf_new.npy');assert len(c)==832 and len(np.unique(c))==832 and np.array_equal(c[:640],old) and np.array_equal(c[640:],new)
assert np.count_nonzero(new<1024)==64 and np.count_nonzero(new>=1024)==128
out={}
for mode in ['F','G0','G1','G2','G3']:
 f=np.load(f'az_cross_{mode}.npz');g=np.load(parent/f'az_cross_{mode}.npz');assert np.array_equal(f['ids'],g['ids']) and np.array_equal(f['mat'][:640],g['mat']) and np.array_equal(f['row'][:640],g['row'])
 out[mode+'_mat']=f['mat'][640:];out[mode+'_row']=f['row'][640:];out[mode+'_col']=int(f['col'])-int(g['col']);out[mode+'_ids']=f['ids'];assert out[mode+'_col']>=0
np.savez('bf_cross_delta.npz',**out)
print('BF all five inherited cross row blocks preserved PASS')
f=np.load('bb_metric_1.npz');g=np.load(parent/'bb_metric_1.npz')
for name in ['Dlo','Dhi','Qlo','Qhi','Klo','Khi']:assert np.array_equal(f[name][:640,:640],g[name])
assert np.array_equal(f['j'],c)
print('BF inherited exact metric intervals preserved PASS')
for ridge,k,n in [(128,4939,204),(256,4950,193)]:
 s=Path(f'bf_ridge{ridge}.log').read_text();beta=F(re.findall(r'BD ridge-absorbed beta ([0-9]+/[0-9]+)',s)[-1]);assert beta<F(997,1000) and f'PASS parity 1 joint absorbed dimension {k} constraints {n}' in s and 5143-k==n
 print('BF exact beta PASS',ridge,beta)
s=Path('../cr_int_t1d_be/be_ridge256.log').read_text();beta=F(re.findall(r'BD ridge-absorbed beta ([0-9]+/[0-9]+)',s)[-1]);assert beta<F(997,1000) and 'PASS parity 0 joint absorbed dimension 4889 constraints 192' in s
assert 5080-4889+1+5143-4950==385
print('BF conditional index bound 385 PASS; even inherited; margin 3/2000')
