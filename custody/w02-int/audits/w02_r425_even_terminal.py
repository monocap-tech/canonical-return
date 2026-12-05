"""R4.25 restartable exact five-direction even terminal sign gate."""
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
rawreceipt=(out/'result.json').read_bytes()
assert hashlib.sha1(b'blob '+str(len(rawreceipt)).encode()+b'\0'+rawreceipt).hexdigest()=='f3594ce673f2d4d7a6f1cb8dbefedb0ace9457ed'
r=json.loads(rawreceipt)
assert r['assembly_checkpoint_sha256']=='19d99e6f774cbf7aed76c8962527bc69946d20fb4d35f68d543f8f176179def1'
assert r['residual_checkpoint_sha256']=='130d50f76b11d1c5280c159e1ffd1824b3362ed2bf7bb478e92024a78e6f418d'
assert r['frequency_merge']['zero_mode_count']==2 and r['frequency_merge']['max_multiplicity']==2
assert r['continuous']['fourier_size']==524288
assert r['status']=='PASS_PRODUCER' and r['columns']==5
assert r['receiver_evidence']=='8c40f199da27b62f2bf3dad62374d66b3a50df44'
assert r['fft_impulse_control']==r['aliased_cell_integral_control']=='PASS'
assert r['continuous']['integer_fft']==r['continuous']['exact_shift_overlay']=='PASS'
assert r['continuous']['cell_count']==131072 and r['continuous']['shift_breakpoints']==48
assert sha(ev/'receiver.npz')=='bda3b374da5258668f4403f12729810332812c24f6275c691c4e6c1a76427e3d'
assert sha(ev/'trial-coordinates.npz')==r['coordinates_sha256']=='592597da454f68eab1116361f89f02a79f53c5fe2b0290fd2dff30ca583bdf1b'
assert sha(out/'assembly-checkpoint.npz')==r['assembly_checkpoint_sha256']
assert sha(out/'residual-checkpoint.npz')==r['residual_checkpoint_sha256']
for name,digest in r['averages_checkpoint']['files'].items():
    assert sha(out/name)==digest
n=5;I=np.eye(n,dtype=object)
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
    assert delta>0 and t>0 and mu==F(17,10000)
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
assert q.shape==(121,n)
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
