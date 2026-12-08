"""Check custody and exact spectral log inequalities; does not substitute for rerunning the auditors."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,re,numpy as np
root=Path(__file__).resolve().parent

def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def verify(base,manifest,names=None):
    count=0
    for line in manifest.read_text().splitlines():
        h,name=line.split()
        if names is not None and name not in names:continue
        assert digest(base/name)==h,(base,name);count+=1
    if names is not None:assert count==len(names)
    return count
for p,par,prev,m,k,n,ridge in [(0,'even','bd',5081,4960,121,1024),(1,'odd','bc',5143,5024,119,512)]:
    parent=root.parent/'cr_int_t1d_bi'/par;old=root.parent/f'cr_int_t1d_{prev}';d=root/par
    count=verify(parent,parent/'bi_projected_sha256.txt')
    count+=verify(parent,old/'array_sha256.txt',{'aq_deficits.npz','as_surplus.npz'})
    count+=verify(parent,old/'aw_sha256.txt',{'aw_low_bounds.npz'})
    count+=verify(parent,old/('bd_derived_sha256.txt' if p==0 else 'az_derived_sha256.txt'),{'az_V.npy','az_base.npz'})
    f=np.load(parent/'bb_metric_input.npz');assert F(str(f['ed']))<F(1,ridge) and np.array_equal(f['carr'],np.load(parent/'az_carr.npy'))
    v=np.load(d/'pole.npz');assert v['poleT'].size==m-(p==0) and v['poleP'].size==960 and v['poleR'].size==[12619,12811][p]
    assert F(str(v['gnormlo']))>0 and F(str(v['gnormlo']))<=F(str(v['gnormhi']))
    for kind in ['pole']+(['const'] if p==0 else []):
        for label in ('T','R','P'):assert F(str(v[kind+label+'err']))<F(1,100000)
    c=np.load(d/f'pole_correction_{ridge}.npz');assert c['pg'].size==m and F(str(c['coef']))<=1/F(str(v['gnormhi'])) and F(str(c['pe']))<F(1,1000)
    if p==0:assert c['const_cross'].size==m-1 and F(str(c['const_cross_error']))<F(1,1000)
    t=(d/f'ridge{ridge}.log').read_text();beta=F(re.findall(r'BD ridge-absorbed beta ([0-9]+/[0-9]+)',t)[-1]);assert beta<F(997,1000) and f'BJ PASS parity {p} joint absorbed dimension {k} constraints {n}' in t and m-k==n
    if p==0:
        t0=(d/'ridge512.log').read_text();beta0=F(re.findall(r'BD ridge-absorbed beta ([0-9]+/[0-9]+)',t0)[-1]);assert beta0<F(997,1000) and 'BJ PASS parity 0 joint absorbed dimension 4955 constraints 126' in t0
    names=['bb_metric_input.npz','az_base.npz','az_V.npy','ba_solve_checkpoint.npz','aq_deficits.npz','as_surplus.npz','aw_low_bounds.npz','az_carr.npy']
    (d/'bj_input_sha256.txt').write_text(''.join(f'{digest(parent/name)}  {name}\n' for name in names))
    print(par,count,'inherited digests match; new input manifest saved (carrier solve checkpoint newly hashed, not historical comparison)')
    print(par,'exact beta PASS',beta,'constraints',n)
assert 121+119==240
print('BJ conditional index <=240, margin 3/2000; no fresh frequency scan or carrier expansion.')
