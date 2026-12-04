"""R4.17 fourth-batch expanded action and incremental signed-energy attachment.
No inverse evaluation or new sign admission. Original action columns untouched.
"""
import hashlib,json,io,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
root=Path.cwd();out=root/'custody/w02-int/r417-even-energy';out.mkdir(parents=True,exist_ok=True)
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
    prev=root/'energy-evidence/custody/w02-int/r413-even-energy'
    pr=json.loads(read(prev/'result.json','26675d8bffe0dfbba3eb52d9cb48e9185ee61c51',True))
    assert pr['status']=='PASS_ATTACHMENT' and pr['columns']==217 and pr['support']==237
    old=npz(read(prev/'even_merged_corrector.npz','b8c07dca2c4b2656263fa7b828ea12b78e81b3ab49c3531796aa5c796572c033'))
    oe=npz(read(prev/'expanded-energy.npz','d338ee840d6deec10e75ff8db2500abf1a16468d58955c44c2808013df0ef1f2'))
    y0=npz(read(prev/'expanded-action.npz','fd8c02a6ff8cc8915030c81c30f5aa9fe9bf146ba9176001157c8b57ee7d5298'))
    assert pr['merged_corrector_sha256']=='b8c07dca2c4b2656263fa7b828ea12b78e81b3ab49c3531796aa5c796572c033'
    assert pr['energy_sha256']=='d338ee840d6deec10e75ff8db2500abf1a16468d58955c44c2808013df0ef1f2'
    assert pr['action_sha256']=='fd8c02a6ff8cc8915030c81c30f5aa9fe9bf146ba9176001157c8b57ee7d5298'
    ev=root/'corrector-evidence/custody/w02-int/r415-even-corrector'
    rr=json.loads(read(ev/'result.json','c72ecebca290cde352cf91bda6acc90342d802cd',True));assert rr['status']=='PASS_CORRECTOR'
    v=npz(read(ev/'even_corrector.npz','c7c8668fee2cdf450cd994c8262abd824c09e87db40ef7d152e5134ea76f9235'))
    tv=npz(read(ev/'even_U_tail.npz','b0e09af3cf4fb0d50bffcd7fd3d99a1db32fff615f6eca6ab94950761fdef204'))
    assert rr['corrector_sha256']=='c7c8668fee2cdf450cd994c8262abd824c09e87db40ef7d152e5134ea76f9235'
    assert rr['tail_sha256']=='b0e09af3cf4fb0d50bffcd7fd3d99a1db32fff615f6eca6ab94950761fdef204'
    assert w['coefficient'].shape==(141,121) and old['coefficient'].shape==(237,96) and v['coefficient'].shape==(157,16)
    assert np.array_equal(v['indices'],np.r_[w['indices'],v['new']])
    assert not np.intersect1d(old['indices'],v['new']).size
    ms=y0['indices'];assert np.array_equal(ms,np.arange(0,16385,2))
    assert y0['Y'].shape==(8193,217) and int(y0['scale'])==10**12
    assert np.array_equal(y0['blocks'],[[0,121],[121,169],[169,185],[185,201],[201,217]])
    assert len(y0['finite_error'])==len(y0['tail_squared'])==5
    y0sha=sha(np.ascontiguousarray(y0['Y'],dtype='<i8').tobytes())
    assert sha(np.ascontiguousarray(y0['Y'][:,:169],dtype='<i8').tobytes())==rr['action_sha256']
    assert sha(np.ascontiguousarray(y0['Y'][:,:201],dtype='<i8').tobytes())==pr['old_action_sha256']
    shards=[(0,2048,'16e39eeecc4e7cb52a983ace24d5fc164dd197e6','d655ae7dadc15626125484c3bb06c08ba3631e3325167e6c78a84a10b712d861'),
        (2050,6144,'012477a2ed7d16bbee7cfeff131fa5c73bca67dd','abf8d522635d9eebf933f0aa4ee49057ae234ed1454f189ecb42911b1aae5418'),
        (6146,11264,'0b844be01a61ea1dd582a682cbc78666ae0431b1','b72541dfec31b9fe2e68469e762afd42dc1b9aa38477a0d356a4ecb1dec6f3ea'),
        (11266,16384,'0ce400113a4fff70803d703b805d7e6f896a4f7f','8d604d10f187b277228870e541191518fbfec128840d231deb9746ee838c4f62')]
    ys=[];ii=[];errs=[];overlaps=0;tested=set()
    for lo,hi,rh,yh in shards:
        p=root/f'action-{lo}/custody/w02-int/r416-even-action/{lo}'
        a=json.loads(read(p/'result.json',rh,True));assert a['status']=='PASS_SHARD' and a['action_sha256']==yh and a['corrector_sha256']==rr['corrector_sha256']
        y=npz(read(p/f'even_U_{lo}_{hi}.npz',yh));ids=np.arange(lo,hi+1,2)
        assert np.array_equal(y['indices'],ids) and y['Y'].shape==(len(ids),16) and y['Y'].dtype==np.int64 and int(y['scale'])==10**12
        e=F(str(y['error']));assert e==F(a['finite_action_error'])==sum(map(F,map(str,y['tile_errors'])),F(0))
        ys.append(y['Y']);ii.append(ids);errs.append(e);overlaps+=a['independent_entry_overlaps'];tested.update(a['independent_test_rows']);assert a['independent_entry_overlaps']==16*len(a['independent_test_rows'])
    assert np.array_equal(np.concatenate(ii),ms) and overlaps==448 and len(tested)==28 and set(rr['new'])<=tested
    Y=np.column_stack([y0['Y'],np.concatenate(ys)]);assert Y.shape==(8193,233) and np.array_equal(Y[:,:217],y0['Y'])
    i=list(map(int,tv['cutoff'])).index(16384)
    errors=list(map(F,map(str,y0['finite_error'])))+[sum(errs,F(0))]
    tails=list(map(F,map(str,y0['tail_squared'])))+[F(str(tv['tail'][i]))];assert min(errors+tails)>=0
    dst=out/'expanded-action.npz'
    np.savez_compressed(dst,Y=Y,indices=ms,scale=str(10**12),blocks=np.array([[0,121],[121,169],[169,185],[185,201],[201,217],[217,233]]),finite_error=strs(errors),tail_squared=strs(tails))
    r.update(status='ACTION_ATTACHED',rows=8193,columns=233,action_sha256=sha(dst.read_bytes()),old_action_sha256=y0sha,
        old_action_file_sha256=pr['action_sha256'],new_action_error=str(errors[-1]),tail_squared=[str(x) for x in tails],independent_entry_overlaps=overlaps)
    save()
    ids=np.union1d(old['indices'],v['indices']);assert len(ids)==253 and np.array_equal(np.setdiff1d(ids,old['indices']),np.sort(v['new']))
    assert int(old['coefficient_scale'])==int(v['coefficient_scale'])==10**60
    C=np.zeros((len(ids),112),object);C[np.searchsorted(ids,old['indices']),:96]=obj(old['coefficient']);C[np.searchsorted(ids,v['indices']),96:]=obj(v['coefficient'])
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
    assert len(ids)==253 and all(n>0 and n%2==0 for n in ids)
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
    assert int(oe['scale'])==den and int(oe['signed_scale'])==D
    oldix=np.array([ix[int(n)] for n in oe['indices']])
    oldl,oldh=obj(oe['signed_lo']),obj(oe['signed_hi'])
    assert oldl.shape==oldh.shape==(237,237)
    assert np.all(l[np.ix_(oldix,oldix)]<=oldh) and np.all(h[np.ix_(oldix,oldix)]>=oldl)
    # Preserve original compressed blocks literally; no recomputation of
    # old A/K/D. New contractions alone use the extended primitive.
    A=obj(oe['A']);K0=obj(oe['K']);D0=obj(oe['D'])
    ea=F(str(oe['A_error']))
    ek0=F(str(oe['K_error']))
    ed0=F(str(oe['D_error']))
    assert A.shape==(121,121) and K0.shape==(96,121) and D0.shape==(96,96)
    kn,ekn=pair(V,evv,W,ew);cross,ecross=pair(V,evv,U,eu);dn,edn=pair(V,evv,V,evv)
    K=np.vstack([K0,kn]);DD=np.block([[D0,cross.T],[cross,dn]])
    ek=ek0+ekn;ed=ed0+2*ecross+edn
    assert K.shape==(112,121) and DD.shape==(112,112) and np.array_equal(DD,DD.T) and np.array_equal(A,A.T)
    assert np.array_equal(K[:96],K0) and np.array_equal(DD[:96,:96],D0)
    arrays={'indices':np.array(ids),'scale':str(den),'signed_lo':strs(l),'signed_hi':strs(h),'signed_scale':str(D),
        'A':strs(A),'K':strs(K),'D':strs(DD),'A_error':str(ea),'K_error':str(ek),'D_error':str(ed),
        'K_new':strs(kn),'D_cross':strs(cross),'D_new':strs(dn),'K_new_error':str(ekn),'D_cross_error':str(ecross),'D_new_error':str(edn),
        'old_K_error':str(ek0),'old_D_error':str(ed0)}
    # Preserve earlier source-specific blocks and radii for later transport.
    for k in ('K_new','D_cross','D_new','K_new_error','D_cross_error','D_new_error','old_K_error','old_D_error'):
        arrays['r413_'+k]=oe[k]
    for k in oe:
        if k.startswith(('r44_','r49_')):arrays[k]=oe[k]
    dst=out/'expanded-energy.npz';np.savez_compressed(dst,**arrays)
    radii={'A':ea,'K':ek,'D':ed,'K_new':ekn,'D_cross':ecross,'D_new':edn}
    r.update(status='PASS_ATTACHMENT',support=len(ids),correctors=112,energy_sha256=sha(dst.read_bytes()),
        radii={k:str(v) for k,v in radii.items()},radius_diagnostics={k:float(v) for k,v in radii.items()},
        old_signed_entry_overlap='PASS',old_energy_blocks='LITERAL_PRESERVED',old_signed_entries_checked=237**2,
        old_energy_sha256=pr['energy_sha256'],signed_form_radius=str(em),
        disposition='complete fourth-batch action and signed-energy attachment; incremental metric and sampled sign gate open')
    save();print('PASS_ATTACHMENT',r['radius_diagnostics'],flush=True)
except Exception as e:
    import traceback
    r.update(last_completed_status=r['status'],status='FAILED',error=repr(e),traceback=traceback.format_exc());save();raise
