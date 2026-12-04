"""R4.13 third-batch expanded action and incremental signed-energy attachment.
No inverse evaluation or new sign admission. Original action columns untouched.
"""
import hashlib,json,io,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
root=Path.cwd();out=root/'custody/w02-int/r413-even-energy';out.mkdir(parents=True,exist_ok=True)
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
    prev=root/'energy-evidence/custody/w02-int/r49-even-energy'
    pr=json.loads(read(prev/'result.json','1fd561a67765e2ffccbca4594e69165c16389c8e',True))
    assert pr['status']=='PASS_ATTACHMENT' and pr['columns']==201 and pr['support']==221
    old=npz(read(prev/'even_merged_corrector.npz','f981e76aedd972214999c5410cf5ec83dee592ad55e6972b686b38afb7ac7ae8'))
    oe=npz(read(prev/'expanded-energy.npz','39a639733234d5d792b7cb949e724b4e0060d5f9dcf1dc56e1aa9aa23ce09ece'))
    y0=npz(read(prev/'expanded-action.npz','8f4bd0fa6edf14f248077595a0170c5de7e483da385f9dd27e5d5b8d297a9bc7'))
    assert pr['merged_corrector_sha256']=='f981e76aedd972214999c5410cf5ec83dee592ad55e6972b686b38afb7ac7ae8'
    assert pr['energy_sha256']=='39a639733234d5d792b7cb949e724b4e0060d5f9dcf1dc56e1aa9aa23ce09ece'
    assert pr['action_sha256']=='8f4bd0fa6edf14f248077595a0170c5de7e483da385f9dd27e5d5b8d297a9bc7'
    ev=root/'corrector-evidence/custody/w02-int/r4112-even-corrector'
    rr=json.loads(read(ev/'result.json','c91bcf7dd0fa11087b76e9e8e140d764d71bac53',True));assert rr['status']=='PASS_CORRECTOR'
    v=npz(read(ev/'even_corrector.npz','8087b638355c04b5256f20d247cda76a3cc09d18caf9899680f2de1896340f58'))
    tv=npz(read(ev/'even_U_tail.npz','b2418cebb79048de652376317c2c05001e4c8dc7f7c8767f00cf6dca0aa62485'))
    assert rr['corrector_sha256']=='8087b638355c04b5256f20d247cda76a3cc09d18caf9899680f2de1896340f58'
    assert rr['tail_sha256']=='b2418cebb79048de652376317c2c05001e4c8dc7f7c8767f00cf6dca0aa62485'
    assert w['coefficient'].shape==(141,121) and old['coefficient'].shape==(221,80) and v['coefficient'].shape==(157,16)
    assert np.array_equal(v['indices'],np.r_[w['indices'],v['new']])
    assert not np.intersect1d(old['indices'],v['new']).size
    ms=y0['indices'];assert np.array_equal(ms,np.arange(0,16385,2))
    assert y0['Y'].shape==(8193,201) and int(y0['scale'])==10**12
    assert np.array_equal(y0['blocks'],[[0,121],[121,169],[169,185],[185,201]])
    assert len(y0['finite_error'])==len(y0['tail_squared'])==4
    y0sha=sha(np.ascontiguousarray(y0['Y'],dtype='<i8').tobytes())
    assert sha(np.ascontiguousarray(y0['Y'][:,:169],dtype='<i8').tobytes())==rr['action_sha256']
    assert sha(np.ascontiguousarray(y0['Y'][:,:185],dtype='<i8').tobytes())==pr['old_action_sha256']
    shards=[(0,2048,'8e7d60fb3e61bda8edd9592d74e4ec1988f19e38','758c5dd75b5c61fadf0a34211523d5d4860e9b33d3b4a3eff1be7848a4e7f3fa'),
        (2050,6144,'85b5c41484df8749237471488c2d3f4feab02df8','c7f825f118a28a28bb8930149e5329d224fb0513a3ecf88da5d9738f7a381abb'),
        (6146,11264,'902a07cbf3e7a65f04853f6ee7d238a910e72c3f','8129be469cf55c3859c42ab7fde2da9b982c35e67550dd3f351809a97722b241'),
        (11266,16384,'514e500a02eff6c72f22d751c6f02ff717968d41','ee757702c903e910761d3726a0d3f8b864142c81ceca37fafe1f901f6857e49a')]
    ys=[];ii=[];errs=[];overlaps=0;tested=set()
    for lo,hi,rh,yh in shards:
        p=root/f'action-{lo}/custody/w02-int/r412-even-action/{lo}'
        a=json.loads(read(p/'result.json',rh,True));assert a['status']=='PASS_SHARD' and a['action_sha256']==yh and a['corrector_sha256']==rr['corrector_sha256']
        y=npz(read(p/f'even_U_{lo}_{hi}.npz',yh));ids=np.arange(lo,hi+1,2)
        assert np.array_equal(y['indices'],ids) and y['Y'].shape==(len(ids),16) and y['Y'].dtype==np.int64 and int(y['scale'])==10**12
        e=F(str(y['error']));assert e==F(a['finite_action_error'])==sum(map(F,map(str,y['tile_errors'])),F(0))
        ys.append(y['Y']);ii.append(ids);errs.append(e);overlaps+=a['independent_entry_overlaps'];tested.update(a['independent_test_rows'])
    assert np.array_equal(np.concatenate(ii),ms) and overlaps==448 and len(tested)==28 and set(rr['new'])<=tested
    Y=np.column_stack([y0['Y'],np.concatenate(ys)]);assert Y.shape==(8193,217) and np.array_equal(Y[:,:201],y0['Y'])
    i=list(map(int,tv['cutoff'])).index(16384)
    errors=list(map(F,map(str,y0['finite_error'])))+[sum(errs,F(0))]
    tails=list(map(F,map(str,y0['tail_squared'])))+[F(str(tv['tail'][i]))];assert min(errors+tails)>=0
    dst=out/'expanded-action.npz'
    np.savez_compressed(dst,Y=Y,indices=ms,scale=str(10**12),blocks=np.array([[0,121],[121,169],[169,185],[185,201],[201,217]]),finite_error=strs(errors),tail_squared=strs(tails))
    r.update(status='ACTION_ATTACHED',rows=8193,columns=217,action_sha256=sha(dst.read_bytes()),old_action_sha256=y0sha,
        old_action_file_sha256=pr['action_sha256'],new_action_error=str(errors[-1]),tail_squared=[str(x) for x in tails],independent_entry_overlaps=overlaps)
    save()
    ids=np.union1d(old['indices'],v['indices']);assert len(ids)==237 and np.array_equal(np.setdiff1d(ids,old['indices']),np.sort(v['new']))
    assert int(old['coefficient_scale'])==int(v['coefficient_scale'])==10**60
    C=np.zeros((len(ids),96),object);C[np.searchsorted(ids,old['indices']),:80]=obj(old['coefficient']);C[np.searchsorted(ids,v['indices']),80:]=obj(v['coefficient'])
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
    assert len(ids)==237 and all(n>0 and n%2==0 for n in ids)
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
    assert oldl.shape==oldh.shape==(221,221)
    assert np.all(l[np.ix_(oldix,oldix)]<=oldh) and np.all(h[np.ix_(oldix,oldix)]>=oldl)
    # Preserve original compressed blocks literally; no recomputation of
    # old A/K/D. New contractions alone use the extended primitive.
    A=obj(oe['A']);K0=obj(oe['K']);D0=obj(oe['D'])
    ea=F(str(oe['A_error']))
    ek0=F(str(oe['K_error']))
    ed0=F(str(oe['D_error']))
    assert A.shape==(121,121) and K0.shape==(80,121) and D0.shape==(80,80)
    kn,ekn=pair(V,evv,W,ew);cross,ecross=pair(V,evv,U,eu);dn,edn=pair(V,evv,V,evv)
    K=np.vstack([K0,kn]);DD=np.block([[D0,cross.T],[cross,dn]])
    ek=ek0+ekn;ed=ed0+2*ecross+edn
    assert K.shape==(96,121) and DD.shape==(96,96) and np.array_equal(DD,DD.T) and np.array_equal(A,A.T)
    assert np.array_equal(K[:80],K0) and np.array_equal(DD[:80,:80],D0)
    arrays={'indices':np.array(ids),'scale':str(den),'signed_lo':strs(l),'signed_hi':strs(h),'signed_scale':str(D),
        'A':strs(A),'K':strs(K),'D':strs(DD),'A_error':str(ea),'K_error':str(ek),'D_error':str(ed),
        'K_new':strs(kn),'D_cross':strs(cross),'D_new':strs(dn),'K_new_error':str(ekn),'D_cross_error':str(ecross),'D_new_error':str(edn),
        'old_K_error':str(ek0),'old_D_error':str(ed0)}
    # Preserve earlier source-specific blocks and radii for later transport.
    for k in ('K_new','D_cross','D_new','K_new_error','D_cross_error','D_new_error','old_K_error','old_D_error'):
        arrays['r49_'+k]=oe[k]
    for k in oe:
        if k.startswith('r44_'):arrays[k]=oe[k]
    dst=out/'expanded-energy.npz';np.savez_compressed(dst,**arrays)
    radii={'A':ea,'K':ek,'D':ed,'K_new':ekn,'D_cross':ecross,'D_new':edn}
    r.update(status='PASS_ATTACHMENT',support=len(ids),correctors=96,energy_sha256=sha(dst.read_bytes()),
        radii={k:str(v) for k,v in radii.items()},radius_diagnostics={k:float(v) for k,v in radii.items()},
        old_signed_entry_overlap='PASS',old_energy_blocks='LITERAL_PRESERVED',old_signed_entries_checked=221**2,
        old_energy_sha256=pr['energy_sha256'],signed_form_radius=str(em),
        disposition='complete third-batch action and signed-energy attachment; incremental metric and sampled sign gate open')
    save();print('PASS_ATTACHMENT',r['radius_diagnostics'],flush=True)
except Exception as e:
    import traceback
    r.update(last_completed_status=r['status'],status='FAILED',error=repr(e),traceback=traceback.format_exc());save();raise
