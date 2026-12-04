"""Restartable terminal sign gate for the frozen R3.3b.1 continuous checkpoint."""
import hashlib,json,sys
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
ev,out=map(Path,sys.argv[1:])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def fr(a):return np.vectorize(lambda x:F(str(x)),otypes=[object])(a)
def obj(a):return np.vectorize(int,otypes=[object])(a)
def rows(a):return max(sum(abs(x) for x in row) for row in a)
def sym(a):return (a+a.T)/2
def save(r):
    tmp=out/'result.tmp';tmp.write_text(json.dumps(r,indent=2)+'\n');tmp.replace(out/'result.json')
r=json.loads((out/'result.json').read_text())
assert r['status']=='PASS_PRODUCER' and r['columns']==33
assert r['receiver_evidence']=='07bf6e185d81561bea8502e33b3773519b3b8f0e'
assert r['fft_impulse_control']==r['aliased_cell_integral_control']=='PASS'
assert r['continuous']['integer_fft']==r['continuous']['exact_shift_overlay']=='PASS'
assert r['continuous']['cell_count']==131072 and r['continuous']['shift_breakpoints']==48
assert sha(ev/'receiver.npz')=='c11d51ae60751ca7825a0c2f6623f4ea6d0b1a88499de27bdb59c2c18adb41fd'
assert sha(ev/'trial-coordinates.npz')==r['coordinates_sha256']=='4c6bf100e48b221bc070ad48d54ff9d65dc5ac62210b7ddc61057a57ac52d650'
assert sha(out/'assembly-checkpoint.npz')==r['assembly_checkpoint_sha256']
assert sha(out/'residual-checkpoint.npz')==r['residual_checkpoint_sha256']
for name,digest in r['averages_checkpoint']['files'].items():
    assert sha(out/name)==digest
n=33;I=np.eye(n,dtype=object)
with np.load(ev/'receiver.npz',allow_pickle=False) as v, np.load(out/'assembly-checkpoint.npz',allow_pickle=False) as c, np.load(out/'residual-checkpoint.npz',allow_pickle=False) as rc:
    m={k:fr(c[k]) for k in ('Gu','Gz','Gs','Gr','Fup','cross','mc')}
    for k in ('Gu','Gz','Gs','Gr','Fup'):
        assert m[k].shape==(n,n) and np.array_equal(m[k],m[k].T)
    for k in ('Gu','Gz','Gs','Gr','nu','ePV','ePS','eZbar'):
        assert np.array_equal(c[k],rc[k])
    ePV,ePS,eZbar,nu=(F(str(c[k])) for k in ('ePV','ePS','eZbar','nu'))
    assert min(ePV,ePS,eZbar,nu)>=0
    assert nu*nu>=rows(m['Gu'])
    assert np.array_equal(m['Fup'],2*sym(m['cross'])-sym(m['mc'])+nu*(2*ePV+ePS+eZbar)*I)
    delta,t,mu=(F(str(v[k])) for k in ('delta','t','mu'))
    assert delta>0 and t>0 and mu==F(53,10000)
    H=m['Fup']+(1+delta*(1+1/t))*m['Gr']+delta*(1+t)*m['Gu']
    E=fr(v['E']);pen=fr(v['penalty']);er=F(str(v['energy_error']))
    assert er>=0
    L=E-pen-H/mu-er*I;assert np.array_equal(L,L.T)
    qdef=F(str(c['Q_gram_defect']))
S=10**14;A=np.vectorize(lambda x:int(x*S//1),otypes=[object])(L)-n*I
# Save exact comparison before any spectral or rank gate, including raw
# assembled L and its symmetric integer lower matrix.
raw=out/'terminal-matrix.npz'
np.savez_compressed(raw,H=np.array(H,str),L=np.array(L,str),integer_comparison=np.array(A,str),scale=str(S),Q_gram_defect=str(qdef))
r['terminal_matrix_sha256']=sha(raw);r['status']='COMPARISON_ATTACHED';save(r)
with np.load(ev/'trial-coordinates.npz',allow_pickle=False) as co:
    q=obj(co['Q']);qs=int(co['Qscale'])
assert q.shape==(119,n)
assert 0<=qdef<1 and rows(np.vectorize(lambda x:F(int(x),qs*qs),otypes=[object])(q.T@q)-I)==qdef
eig=np.linalg.eigvalsh(np.array(L,float))
def ldl(k):
    B=np.vectorize(lambda x:F(int(x),S),otypes=[object])(A-k*I)
    for i in range(n):
        pivot=B[i,i]
        if pivot<=0:return False
        for j in range(i+1,n):
            for l in range(j,n):
                B[l,j]=B[j,l]=B[l,j]-B[l,i]*B[j,i]/pivot
    return True
positive=ldl(0);lower=F(0)
if positive:
    k=max(0,int(eig[0]*S/2))
    # A numerical target is optional: shrink rather than abort a positive
    # exact comparison if the proposed shifted lower bound is too ambitious.
    while k>0 and not ldl(k):k//=2
    assert ldl(k);lower=F(k,S)
dst=out/'comparison.npz'
np.savez_compressed(dst,**{k:np.array(m[k],str) for k in ('Gu','Gz','Gs','Gr','Fup')},
    H=np.array(H,str),L=np.array(L,str),integer_comparison=np.array(A,str),scale=str(S),Q_gram_defect=str(qdef),lower=str(lower))
r['comparison']={'minimum_eigenvalue_diagnostic':float(eig[0]),'positive_count_diagnostic':int(sum(eig>0)),
    'exact_ldl_positive':positive,'lower':str(lower),'Q_gram_defect':str(qdef),'output_sha256':sha(dst),
    'acceptance':'candidate only pending independent physical audit' if positive else 'insufficient upper bound; no negativity inference'}
r['status']='PASS';save(r)
print(json.dumps(r['comparison'],indent=2),flush=True)
