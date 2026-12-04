"""R4.4 even expanded action and original signed-energy attachment.
No inverse evaluation or new sign admission. Original action columns untouched.
"""
import hashlib,json,io,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
root=Path.cwd();out=root/'custody/w02-int/r44-even-energy';out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p,h,git=False):
    b=p.read_bytes();assert (blob(b) if git else sha(b))==h,p;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def obj(a):return np.vectorize(int,otypes=[object])(a)
def strs(a):return np.array(a,str)
def norm(a,s):
    q=sum(int(x)**2 for x in a.flat);r=isqrt(q);return F(r+(r*r<q),s)
def up(x,s=10**70):return F(-((-x.numerator*s)//x.denominator),s)
def fm(a,s):return np.vectorize(lambda x:F(int(x),s),otypes=[object])(a)
def rows(a):return max(sum(abs(v) for v in row) for row in a)
r={'status':'INCOMPLETE','scope':'conditional expanded even action and exact finite signed energy; no Schur sign','conditional_index':203}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
save()
try:
    inv=root/'inventory-evidence/custody/w02-int/r40-even-inventory'
    rec=json.loads(read(inv/'result.json','7f088790f9ff23bf09030307c25f8d0ab46ea29b',True));assert rec['status']=='PASS_INVENTORY'
    inventory={(a['stage'],a['member']):a for a in json.loads(read(inv/'inventory.json',rec['inventory_sha256']))}
    zs={}
    for st in ('BO','BP','CA'):
        b=b''.join(p.read_bytes() for p in sorted((root/'custody/T1D-archives/parts'/f'CR-INT-T1D-{st}-reproducibility.zip').glob('part-*.bin')))
        assert len(b)==rec['archives'][st]['bytes'] and sha(b)==rec['archives'][st]['sha256']
        zs[st]=zipfile.ZipFile(io.BytesIO(b))
    def get(st,p):
        b=zs[st].read(p);assert sha(b)==inventory[(st,p)]['sha256'];return b
    def load(st,p):return npz(get(st,p))
    w=load('BO','cr_int_t1d_bo/even_normalization.npz');j=load('BO','cr_int_t1d_bo/even_joint.npz');w['indices']=j['indices']
    ht=load('BO','cr_int_t1d_bo/even_tail.npz')
    bp=load('BP','even_head_full.npz')
    old=load('CA','cr_int_t1d_ca/even_merged_corrector.npz')
    oe=load('CA','cr_int_t1d_ca/even_BQ_energy.npz')
    y0=load('CA','cr_int_t1d_ca/even_combined_projection.npz')
    t0=load('CA','cr_int_t1d_ca/even_merged_tail.npz')
    ev=root/'corrector-evidence/custody/w02-int/r42-even-corrector'
    rr=json.loads(read(ev/'result.json','dd38d7fdc2843fe18b2f9fa22ffffc0bb820835e',True));assert rr['status']=='PASS_CORRECTOR'
    v=npz(read(ev/'even_corrector.npz',rr['corrector_sha256']))
    tv=npz(read(ev/'even_U_tail.npz',rr['tail_sha256']))
    assert rr['corrector_sha256']=='40cb0798f7faa1a9bed6cb2b8de4b5db217f9ab1dcb23f345dadf51c7e39804b'
    assert rr['tail_sha256']=='cf28203114324f6d68a780622873fe2865f00ccd002766e8755cc89e62aa4222'
    assert w['coefficient'].shape==(141,121) and old['coefficient'].shape==(189,48) and v['coefficient'].shape==(157,16)
    assert np.array_equal(v['indices'],np.r_[w['indices'],v['new']])
    assert not np.intersect1d(old['indices'],v['new']).size
    ms=bp['indices'];assert np.array_equal(ms,np.arange(0,16385,2))
    assert y0['Y'].shape==(8193,169) and np.array_equal(y0['Y'][:,:121],bp['Y'])
    assert int(y0['Yscale'])==int(bp['scale'])==10**12
    assert F(str(y0['head_error']))==F(str(bp['error']))
    y0sha=sha(np.ascontiguousarray(y0['Y'],dtype='<i8').tobytes());assert y0sha==rr['action_sha256']=='c5143885c455330f4f33ee481c93e2198ca152ef26a7dd84b2fb676771d7c304'
    shards=[(0,2048,'e5e4072af32b7f86638bbabb98ad2f060170c1d4','3df4b77b80c5a4d17cb170f8cde3811a704cbbc5c2b2a31a910811ff4f1c256d'),
        (2050,6144,'62705de1fd70d3dd353e48fe8c1f2665982217be','deaf87905093527f670f7cab3e6eb6aebc0b503f8f939c84cbba0cf2d911e4f7'),
        (6146,11264,'255e39deb4bff6eee299ca1a16c849068e32b134','82c76e7822e220165f2adde12cd23d94de903cd8a08ef13dce9ac4afc518519a'),
        (11266,16384,'ac33b9804b9bce5abb7371cb65e2d60c7bf6898d','564070e6c8100e4faab24c691dd77d5cd6f1253b4fbc6842b9c7d766eb9aad9b')]
    ys=[];ii=[];errs=[];overlaps=0
    for lo,hi,rh,yh in shards:
        p=root/f'action-{lo}/custody/w02-int/r43-even-action/{lo}'
        a=json.loads(read(p/'result.json',rh,True));assert a['status']=='PASS_SHARD' and a['action_sha256']==yh and a['corrector_sha256']==rr['corrector_sha256']
        y=npz(read(p/f'even_U_{lo}_{hi}.npz',yh));ids=np.arange(lo,hi+1,2)
        assert np.array_equal(y['indices'],ids) and y['Y'].shape==(len(ids),16) and y['Y'].dtype==np.int64 and int(y['scale'])==10**12
        e=F(str(y['error']));assert e==F(a['finite_action_error'])==sum(map(F,map(str,y['tile_errors'])),F(0))
        ys.append(y['Y']);ii.append(ids);errs.append(e);overlaps+=a['independent_entry_overlaps']
    assert np.array_equal(np.concatenate(ii),ms) and overlaps==224
    Y=np.column_stack([y0['Y'],np.concatenate(ys)]);assert Y.shape==(8193,185) and np.array_equal(Y[:,:169],y0['Y'])
    assert np.array_equal(ht['cutoff'],t0['cutoff']) and np.array_equal(ht['cutoff'],tv['cutoff'])
    cut=list(map(int,ht['cutoff']));i=cut.index(16384)
    errors=[F(str(bp['error'])),F(str(y0['U_error'])),sum(errs,F(0))]
    tails=[F(str(a['tail'][i])) for a in (ht,t0,tv)];assert min(errors+tails)>=0
    dst=out/'expanded-action.npz'
    np.savez_compressed(dst,Y=Y,indices=ms,scale=str(10**12),blocks=np.array([[0,121],[121,169],[169,185]]),finite_error=strs(errors),tail_squared=strs(tails))
    r.update(status='ACTION_ATTACHED',rows=8193,columns=185,action_sha256=sha(dst.read_bytes()),old_action_sha256=y0sha,
        new_action_error=str(errors[2]),tail_squared=[str(x) for x in tails],independent_entry_overlaps=overlaps)
    save()
    # Preserve exact common-grid merged corrector synthesis.
    ids=np.union1d(old['indices'],v['indices']);assert len(ids)==205 and np.array_equal(np.setdiff1d(ids,old['indices']),np.sort(v['new']))
    assert int(old['coefficient_scale'])==int(v['coefficient_scale'])==10**60
    C=np.zeros((len(ids),64),object);C[np.searchsorted(ids,old['indices']),:48]=obj(old['coefficient']);C[np.searchsorted(ids,v['indices']),48:]=obj(v['coefficient'])
    err=F(str(old['coefficient_error']))+F(str(v['coefficient_error']))
    dst=out/'even_merged_corrector.npz'
    np.savez_compressed(dst,indices=ids,coefficient=strs(C),coefficient_scale=str(10**60),coefficient_error=str(err))
    r['merged_corrector_sha256']=sha(dst.read_bytes());save()
    # Original full signed finite support, zero pole reference. Exact integer
    # contractions and separate source matrix/coefficient radii. Validate
    # archived old K,D overlap; retain their original enclosures alongside.
    prim=get('BO','cr_int_t1d_bo/bn_energy.py');assert sha(prim)=='11f2e6aadec7f1997366b50a081bd49e80a4f368b478c41bbec740d629190efa'
    (out/'bn_energy.py').write_bytes(prim);sys.path.insert(0,str(out))
    from bn_energy import build,D
    ids=sorted(set(map(int,np.r_[w['indices'],old['indices'],v['indices']])))
    assert len(ids)==205 and all(n>0 and n%2==0 for n in ids)
    ix={n:i for i,n in enumerate(ids)};S=10**80
    def embed(a):
        c=obj(a['coefficient']);B=np.zeros((len(ids),c.shape[1]),object)
        B[[ix[int(n)] for n in a['indices']]]=c*S//int(a['coefficient_scale'])
        return B,F(str(a['coefficient_error']))+F(c.size,S)
    W,ew=embed(w);U,eu=embed(old);V,evv=embed(v)
    a,_=build([0]+ids,0)
    l=np.array([[x.l for x in row] for row in a],object);h=np.array([[x.h for x in row] for row in a],object);del a
    assert np.array_equal(l,l.T) and np.array_equal(h,h.T)
    M=(l+h)//2;rad=np.maximum(M-l,h-M);nm=norm(M,D);em=norm(rad,D)
    den=S*S*D
    def pair(X,ex,Y,ey):
        nx,ny=norm(X,S),norm(Y,S)
        center=X.T@M@Y
        e=up(nm*(nx*ey+ny*ex+ex*ey)+em*(nx+ex)*(ny+ey))
        return center,e
    blocks={k:pair(X,ex,Y,ey) for k,X,ex,Y,ey in [('A',W,ew,W,ew),('K_old',U,eu,W,ew),('D_old',U,eu,U,eu),('K_new',V,evv,W,ew),('D_cross',V,evv,U,eu),('D_new',V,evv,V,evv)]}
    diffs={}
    for name,oldname in [('K_old','K'),('D_old','D')]:
        a,e=blocks[name];b=obj(oe[oldname]);bs=int(oe['scale']);be=F(str(oe[oldname+'error']))
        diff=norm(a*bs-b*den,den*bs);assert diff<=e+be,(name,float(diff),float(e+be))
        diffs[name]={'difference_upper':str(diff),'old_radius':str(be),'new_radius':str(e)}
    A,ea=blocks['A'];dev=rows(fm(A,den)-np.eye(121,dtype=object))
    eps=F(str(w['relative_error']))
    # Direct head may be weaker than BO's independent relative estimate.
    # Record both; do not assert a sufficient row-norm bound is necessary.
    arrays={'indices':np.array(ids),'scale':str(den),'signed_lo':strs(l),'signed_hi':strs(h),'signed_scale':str(D)}
    for name,(a,e) in blocks.items():
        arrays[name]=strs(a);arrays[name+'_error']=str(e)
    arrays.update(old_K=oe['K'],old_D=oe['D'],old_scale=oe['scale'],old_Kerror=oe['Kerror'],old_Derror=oe['Derror'],BO_eps=str(eps))
    dst=out/'expanded-energy.npz';np.savez_compressed(dst,**arrays)
    r.update(status='PASS_ATTACHMENT',support=len(ids),energy_sha256=sha(dst.read_bytes()),
        radii={k:str(e) for k,(_,e) in blocks.items()},radius_diagnostics={k:float(e) for k,(_,e) in blocks.items()},
        old_interval_overlap=diffs,head_identity_row_bound=str(dev+ea),head_identity_row_decimal=float(dev+ea),
        BO_eps_decimal=float(eps),signed_form_radius=str(em),
        disposition='complete action and signed finite energy attachment only; incremental metric cross/new block and candidate sign remain open')
    save();print('PASS_ATTACHMENT',r['radius_diagnostics'],flush=True)
except Exception as e:
    r.update(error=repr(e));save();raise
