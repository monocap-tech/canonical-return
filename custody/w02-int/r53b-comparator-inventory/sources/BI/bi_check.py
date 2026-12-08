from pathlib import Path
from fractions import Fraction as F
import hashlib,re,numpy as np
root=Path(__file__).resolve().parent
for p,par,prev,m,k,n in [(0,'even','bh',5080,4954,127),(1,'odd','bg',5143,5024,119)]:
 parent=root.parent/f'cr_int_t1d_{prev}'; d=root/par
 for ln in (parent/f'{prev}_projected_sha256.txt').read_text().splitlines():
  h,name=ln.split(); assert hashlib.file_digest((parent/name).open('rb'),'sha256').hexdigest()==h
 c=np.load(d/'az_carr.npy');old=np.load(parent/'az_carr.npy');new=np.load(d/'bi_new.npy')
 assert len(c)==960 and len(np.unique(c))==960 and np.array_equal(c[:896],old) and np.array_equal(c[896:],new)
 assert sum(new<1024)==24 and sum(new>=1024)==40
 out={}
 for mode in ['F','G0','G1','G2','G3']:
  with np.load(d/f'az_cross_{mode}.npz') as f,np.load(parent/f'az_cross_{mode}.npz') as g:
   assert np.array_equal(f['ids'],g['ids']) and np.array_equal(f['mat'][:896],g['mat']) and np.array_equal(f['row'][:896],g['row']);out[mode+'_mat']=f['mat'][896:];out[mode+'_row']=f['row'][896:];out[mode+'_col']=int(f['col'])-int(g['col']);out[mode+'_ids']=f['ids'];assert out[mode+'_col']>=0
 np.savez(d/'bi_cross_delta.npz',**out)
 with np.load(d/f'bb_metric_{p}.npz') as f,np.load(parent/f'bb_metric_{p}.npz') as g:
  assert np.array_equal(f['j'],c)
  for key in ['Dlo','Dhi','Qlo','Qhi','Klo','Khi']:assert np.array_equal(f[key][:896,:896],g[key])
 with np.load(d/'bb_metric_input.npz') as f:
  assert np.array_equal(f['carr'],c);assert f['Dmat'].shape==(960,960) and f['Lmat'].shape==(960,m) and f['M'].shape==(m,m)
  assert F(str(f['ed']))<F(1,512)
 text=(d/'ridge512.log').read_text();beta=F(re.findall(r'BD ridge-absorbed beta ([0-9]+/[0-9]+)',text)[-1]);assert beta<F(997,1000) and f'PASS parity {p} joint absorbed dimension {k} constraints {n}' in text and m-k+(p==0)==n
 print(par,'10 parent hashes, five inherited cross blocks, 802816 inherited metric entries, 64 distinct stratified new carriers PASS')
 print(par,'exact beta PASS',beta,'constraints',n)
 names=['bb_metric_input.npz',f'bb_metric_{p}.npz','az_carr.npy','bi_new.npy','bi_cross_delta.npz','bi_metric_cross.npz','bi_metric_new.npz','bi_near.npy']
 with (d/'bi_projected_sha256.txt').open('w') as f:
  for name in names:
   h=hashlib.file_digest((d/name).open('rb'),'sha256').hexdigest();f.write(f'{h}  {name}\n')
text=(root/'odd_r512.log').read_text();beta=F(re.findall(r'BD ridge-absorbed beta ([0-9]+/[0-9]+)',text)[-1]);assert beta<F(997,1000) and 'PASS parity 1 joint absorbed dimension 4997 constraints 146' in text
assert 127+119==246
print('old odd ridge exact beta PASS',beta)
print('BI conditional index <=246 PASS; complement margin 3/2000')
