"""R4.29 restartable exact five-direction even terminal sign gate."""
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
assert hashlib.sha1(b'blob '+str(len(rawreceipt)).encode()+b'\0'+rawreceipt).hexdigest()=='74176468927cbbb82d71820572cf859267ded08a'
r=json.loads(rawreceipt)
assert r['assembly_checkpoint_sha256']=='cd0506e8e60124fb09aef767605be95950b00b499aa11b5105899438a48d0272'
assert r['residual_checkpoint_sha256']=='f426cf83168555b8f3be2460b5620bdb3ac603c8eb7bdd8a03558d9caa09aca3'
assert r['frequency_merge']['zero_mode_count']==2 and r['frequency_merge']['max_multiplicity']==2
assert r['continuous']['fourier_size']==1048576
assert r['status']=='PASS_PRODUCER' and r['columns']==5
assert r['receiver_evidence']=='8c40f199da27b62f2bf3dad62374d66b3a50df44'
assert r['refined_evidence']=='7354b661dcb5786b456145780fecd1f2dfaa4685'
assert r['sampled_proposal']['response_sha256']=='051ab60ebd917df2738d8cda480b258ea6a21169a46cc0711c85ac5a67abf5ff'
assert r['fft_impulse_control']==r['aliased_cell_integral_control']=='PASS'
assert r['continuous']['integer_fft']==r['continuous']['exact_shift_overlay']=='PASS'
assert r['continuous']['cell_count']==262144 and r['continuous']['shift_breakpoints']==48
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
    E=fr(v['E']);D=fr(v['D']);er=F(str(v['energy_error']))
    assert er>=0 and np.array_equal(fr(v['penalty']),(1+1/delta)*D/mu)
    # Retune only positive scalar Young parameters; actual Gr stays literal.
    # Floating eigenvalues select a candidate, exact LDL determines acceptance.
    def build(d,tt):
        hh=m['Fup']+(1+d*(1+1/tt))*m['Gr']+d*(1+tt)*m['Gu']
        pp=(1+1/d)*D/mu
        return hh,E-pp-hh/mu-er*I
    original=build(delta,t)[1]
    candidates=[]
    for d in (F(1,100),F(1,50),F(1,25),F(3,50),F(2,25),F(1,10),F(3,20),F(1,5),F(3,10),F(1,2)):
        for tt in (F(1,32),F(1,16),F(1,8),F(1,4),F(1,2),F(1),F(2),F(4)):
            hh,ll=build(d,tt)
            candidates.append((float(np.linalg.eigvalsh(np.array(ll,float))[0]),d,tt))
    best,delta,t=max(candidates)
    H,L=build(delta,t);assert np.array_equal(L,L.T)
    r['retuning']={'delta':str(delta),'t':str(t),'candidates':len(candidates),'original_minimum_diagnostic':float(np.linalg.eigvalsh(np.array(original,float))[0]),'scope':'literal refined residual Gram, unchanged receiver and transport budget D; no scaled residuals'}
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
