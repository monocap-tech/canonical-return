"""Check inherited custody and recorded exact inequalities; not a substitute for a fresh audit."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,numpy as np
root=Path(__file__).resolve().parent

def verify(path,manifest):
    count=0
    for line in manifest.read_text().splitlines():
        h,n=line.split()
        with (path/n).open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==h,(path,n)
        count+=1
    return count

for p,par,k,mu,lo in [(0,'even',121,F(17,10000),F(177,100)),(1,'odd',119,F(53,10000),F(187,100))]:
    parent=root.parent/'cr_int_t1d_bi'/par;bj=root.parent/'cr_int_t1d_bj'/par;d=root/par
    count=verify(parent,bj/'bj_input_sha256.txt')
    count+=verify(parent,parent/'bi_projected_sha256.txt')
    a=np.load(d/'exceptional.npz');gram=np.load(d/'physical_gram.npz');f=np.load(d/'pole.npz')
    assert a['E'].shape==([5081,5143][p],k) and a['parity']==p
    assert F(str(a['beta']))<F(997,1000) and F(str(a['beta']))<1-2*mu
    assert F(str(a['rho']))<F(35 if p==0 else 34,10**6)
    assert F(str(gram['lower']))>lo and F(str(gram['upper']))<12
    assert F(str(gram['error']))<F(1,10000)
    assert np.array_equal(f['poleT'],np.load(bj/'pole.npz')['poleT'])
    # Physical synthesis dictionary, exact rational weights; square roots are mathematical, not floating coefficients.
    W=10**8;z=np.load(parent/'aq_deficits.npz');low=np.load(parent/'aw_low_bounds.npz')['d'];pl=np.arange(1 if p else 2,1024,2,dtype=np.int64);lj=pl[2*low[pl]<W]
    j=np.r_[lj,z[f'j{p}']];w=np.r_[W-2*low[lj],z[f'b{p}']]
    if not p:
        b0=F(str(f['b0']));assert b0*W==int(b0*W);j=np.r_[j,0];w=np.r_[w,int(b0*W)]
    assert len(j)==a['E'].shape[0] and np.all(w>0) and len(np.unique(j))==len(j) and np.all(j%2==p)
    np.savez_compressed(d/'physical_dictionary.npz',indices=j,weights=w,weight_scale=W,parity=p)
    print(par,'input hashes',count,'PASS, physical basis',k,'mu',mu,'Gram lower >',lo,'upper <12',flush=True)
print('BK PASS both parities: conditional index <=240; parity margins >=17/10000, 53/10000; no signed Schur matrix evaluated.')
