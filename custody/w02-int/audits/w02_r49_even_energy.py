"""R4.9 second-batch expanded action and incremental signed-energy attachment.
No inverse evaluation or new sign admission. Original action columns untouched.
"""
import hashlib,json,io,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
root=Path.cwd();out=root/'custody/w02-int/r49-even-energy';out.mkdir(parents=True,exist_ok=True)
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
    prev=root/'energy-evidence/custody/w02-int/r44-even-energy'
    pr=json.loads(read(prev/'result.json','26845f046d7e0c921b094c66becd3e98b462f35c',True))
    assert pr['status']=='PASS_ATTACHMENT' and pr['columns']==185 and pr['support']==205
    old=npz(read(prev/'even_merged_corrector.npz','c25ec13da1d41ebcf6fa1b545d34d4959eb8c864a4bfbd2a2e40421d97d983be'))
    oe=npz(read(prev/'expanded-energy.npz','5a986adef2baafd84a442abbe9218242f77cabcf0a7e74d6401b8506ceb629e6'))
    y0=npz(read(prev/'expanded-action.npz','fc4cc9714f65066abb27c3f31d54213fd5812195a90dfab9053bb8480d429dd1'))
    assert pr['merged_corrector_sha256']=='c25ec13da1d41ebcf6fa1b545d34d4959eb8c864a4bfbd2a2e40421d97d983be'
    assert pr['energy_sha256']=='5a986adef2baafd84a442abbe9218242f77cabcf0a7e74d6401b8506ceb629e6'
    assert pr['action_sha256']=='fc4cc9714f65066abb27c3f31d54213fd5812195a90dfab9053bb8480d429dd1'
    ev=root/'corrector-evidence/custody/w02-int/r47-even-corrector'
    rr=json.loads(read(ev/'result.json','84b2f39890476c931d7626feda98a03e54909e57',True));assert rr['status']=='PASS_CORRECTOR'
    v=npz(read(ev/'even_corrector.npz','c3248aa8954d7f309db4b83681fced7e527d0d6fc072dadaafca20b5f7cafbee'))
    tv=npz(read(ev/'even_U_tail.npz','e4b734b66ce493b6930fa5df9cf94a0e028f0172586ef49548355c03a2685219'))
    assert rr['corrector_sha256']=='c3248aa8954d7f309db4b83681fced7e527d0d6fc072dadaafca20b5f7cafbee'
    assert rr['tail_sha256']=='e4b734b66ce493b6930fa5df9cf94a0e028f0172586ef49548355c03a2685219'
    assert w['coefficient'].shape==(141,121) and old['coefficient'].shape==(205,64) and v['coefficient'].shape==(157,16)
    assert np.array_equal(v['indices'],np.r_[w['indices'],v['new']])
    assert not np.intersect1d(old['indices'],v['new']).size
    ms=y0['indices'];assert np.array_equal(ms,np.arange(0,16385,2))
    assert y0['Y'].shape==(8193,185) and int(y0['scale'])==10**12
    assert np.array_equal(y0['blocks'],[[0,121],[121,169],[169,185]])
    assert len(y0['finite_error'])==len(y0['tail_squared'])==3
    y0sha=sha(np.ascontiguousarray(y0['Y'],dtype='<i8').tobytes())
    assert sha(np.ascontiguousarray(y0['Y'][:,:169],dtype='<i8').tobytes())==pr['old_action_sha256']==rr['action_sha256']
    shards=[(0,2048,'89d1c99e27d4e9f4caa1928b02d4a4fddf521947','b985252a0d9446c850c6e91ff6255dc6fff38f4ce8e47a72bfa80ad06f058eb0'),
        (2050,6144,'7a8b609ab8913927c9edf3818785cbd4c639b8dd','e2fb795fb3290be70978e38d2080ec876ce2baa77606cb3ae4efdb37b21bdbf8'),
        (6146,11264,'0265804db74020ef649d2164f4d397521e6fd7b4','bfb64a9498d95d45b16c6eff9843ba420f4b376d90ffd1ad99eea69685634ba3'),
        (11266,16384,'e9c523262a48ae6afdb32544d909edf9fd425f61','aa0de6e4f7e2599223a57ffa9c5c99fac0479dc4d9448ae86797ca32b2d9c280')]
    ys=[];ii=[];errs=[];overlaps=0
    for lo,hi,rh,yh in shards:
        p=root/f'action-{lo}/custody/w02-int/r48-even-action/{lo}'
        a=json.loads(read(p/'result.json',rh,True));assert a['status']=='PASS_SHARD' and a['action_sha256']==yh and a['corrector_sha256']==rr['corrector_sha256']
        y=npz(read(p/f'even_U_{lo}_{hi}.npz',yh));ids=np.arange(lo,hi+1,2)
        assert np.array_equal(y['indices'],ids) and y['Y'].shape==(len(ids),16) and y['Y'].dtype==np.int64 and int(y['scale'])==10**12
        e=F(str(y['error']));assert e==F(a['finite_action_error'])==sum(map(F,map(str,y['tile_errors'])),F(0))
        ys.append(y['Y']);ii.append(ids);errs.append(e);overlaps+=a['independent_entry_overlaps']
    assert np.array_equal(np.concatenate(ii),ms) and overlaps==224
    Y=np.column_stack([y0['Y'],np.concatenate(ys)]);assert Y.shape==(8193,201) and np.array_equal(Y[:,:185],y0['Y'])
    i=list(map(int,tv['cutoff'])).index(16384)
    errors=list(map(F,map(str,y0['finite_error'])))+[sum(errs,F(0))]
    tails=list(map(F,map(str,y0['tail_squared'])))+[F(str(tv['tail'][i]))];assert min(errors+tails)>=0
    dst=out/'expanded-action.npz'
    np.savez_compressed(dst,Y=Y,indices=ms,scale=str(10**12),blocks=np.array([[0,121],[121,169],[169,185],[185,201]]),finite_error=strs(errors),tail_squared=strs(tails))
    r.update(status='ACTION_ATTACHED',rows=8193,columns=201,action_sha256=sha(dst.read_bytes()),old_action_sha256=y0sha,
        old_action_file_sha256=pr['action_sha256'],new_action_error=str(errors[-1]),tail_squared=[str(x) for x in tails],independent_entry_overlaps=overlaps)
    save()
    ids=np.union1d(old['indices'],v['indices']);assert len(ids)==221 and np.array_equal(np.setdiff1d(ids,old['indices']),np.sort(v['new']))
    assert int(old['coefficient_scale'])==int(v['coefficient_scale'])==10**60
    C=np.zeros((len(ids),80),object);C[np.searchsorted(ids,old['indices']),:64]=obj(old['coefficient']);C[np.searchsorted(ids,v['indices']),64:]=obj(v['coefficient'])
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
    assert len(ids)==221 and all(n>0 and n%2==0 for n in ids)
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
    assert oldl.shape==oldh.shape==(205,205)
    assert np.all(l[np.ix_(oldix,oldix)]<=oldh) and np.all(h[np.ix_(oldix,oldix)]>=oldl)
    # Preserve original compressed blocks literally; no recomputation of
    # old A/K/D. New contractions alone use the extended primitive.
    A=obj(oe['A']);K0=np.vstack([obj(oe['K_old']),obj(oe['K_new'])])
    dc=obj(oe['D_cross']);D0=np.block([[obj(oe['D_old']),dc.T],[dc,obj(oe['D_new'])]])
    ea=F(str(oe['A_error']))
    ek0=F(str(oe['K_old_error']))+F(str(oe['K_new_error']))
    ed0=F(str(oe['D_old_error']))+2*F(str(oe['D_cross_error']))+F(str(oe['D_new_error']))
    assert A.shape==(121,121) and K0.shape==(64,121) and D0.shape==(64,64)
    kn,ekn=pair(V,evv,W,ew);cross,ecross=pair(V,evv,U,eu);dn,edn=pair(V,evv,V,evv)
    K=np.vstack([K0,kn]);DD=np.block([[D0,cross.T],[cross,dn]])
    ek=ek0+ekn;ed=ed0+2*ecross+edn
    assert K.shape==(80,121) and DD.shape==(80,80) and np.array_equal(DD,DD.T) and np.array_equal(A,A.T)
    assert np.array_equal(K[:64],K0) and np.array_equal(DD[:64,:64],D0)
    arrays={'indices':np.array(ids),'scale':str(den),'signed_lo':strs(l),'signed_hi':strs(h),'signed_scale':str(D),
        'A':strs(A),'K':strs(K),'D':strs(DD),'A_error':str(ea),'K_error':str(ek),'D_error':str(ed),
        'K_new':strs(kn),'D_cross':strs(cross),'D_new':strs(dn),'K_new_error':str(ekn),'D_cross_error':str(ecross),'D_new_error':str(edn),
        'old_K_error':str(ek0),'old_D_error':str(ed0)}
    # Preserve earlier source-specific blocks and radii for later transport.
    for k in ('K_old','D_old','K_new','D_cross','D_new','K_old_error','D_old_error','K_new_error','D_cross_error','D_new_error'):
        arrays['r44_'+k]=oe[k]
    dst=out/'expanded-energy.npz';np.savez_compressed(dst,**arrays)
    radii={'A':ea,'K':ek,'D':ed,'K_new':ekn,'D_cross':ecross,'D_new':edn}
    r.update(status='PASS_ATTACHMENT',support=len(ids),correctors=80,energy_sha256=sha(dst.read_bytes()),
        radii={k:str(v) for k,v in radii.items()},radius_diagnostics={k:float(v) for k,v in radii.items()},
        old_signed_entry_overlap='PASS',old_energy_blocks='LITERAL_PRESERVED',old_signed_entries_checked=205**2,
        old_energy_sha256=pr['energy_sha256'],signed_form_radius=str(em),
        disposition='complete second-batch action and signed-energy attachment; incremental metric and sampled sign gate open')
    save();print('PASS_ATTACHMENT',r['radius_diagnostics'],flush=True)
except Exception as e:
    r.update(error=repr(e));save();raise
