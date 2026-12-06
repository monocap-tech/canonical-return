"""R4.39: rebuild BN signed energy and attach BO reconstructed lift to
the original frozen normalization map. No replacement trial directions.
Directed scalar evaluator inherited; exact contractions and norm tests.
"""
import hashlib,io,json,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]).resolve();name=sys.argv[2];p=int(name=='odd')
assert name in ('even','odd');out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','parity':name,'scope':'BN directed signed energy replay and frozen BO normalization transfer','promotion':'WITHHELD','standing_conditional_index':203,'candidate_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(f,h,git=False):
    b=f.read_bytes();assert (blob(b) if git else sha(b))==h,f;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def obj(a):return np.vectorize(int,otypes=[object])(a)
def strs(a):return np.array(a,dtype=str)
def sqrtup(q,g=10**100):
    assert q>=0
    t=isqrt(q.numerator*g*g//q.denominator)
    return F(t+(F(t*t,g*g)<q),g)
def norm(a,s):
    v=sum(int(x)**2 for x in a.flat);t=isqrt(v);return F(t+(t*t<v),s)
def rows(a):return max(sum(abs(int(v)) for v in row) for row in a)
def op(a,s):
    G=a@a.T if a.shape[0]<=a.shape[1] else a.T@a
    return min(norm(a,s),sqrtup(F(rows(G),s*s)))
def archive(st,digest):
    raw=b''.join(x.read_bytes() for x in sorted((root/'custody/T1D-archives/parts'/f'CR-INT-T1D-{st}-reproducibility.zip').glob('part-*.bin')))
    assert sha(raw)==digest
    return zipfile.ZipFile(io.BytesIO(raw))
save()
try:
    ev=root/'joint-evidence/custody/w02-int/r438-bo-lift-replay'/name
    j=json.loads(read(ev/'result.json','f359f9e57946c25334263ae686500d872cc2d163' if p else 'eedfc213510376e168fc7665354ec0bfea89cb65',True))
    assert j['status'] in ('PASS_BO_JOINT_REPLAY','PASS_BO_JOINT_REPLAY_NEW_RADIUS')
    bo=archive('BO','de9ed042d12afda71513b8110d0cf10cab84451e20aa4e7546d9dde2dfb54fb4')
    bn=archive('BN','bbacffd4300d895415b7506d69bd51cbc8437e6017b2851e2f62879ee35b3d5a')
    def get(st,z,n):
        v=j['inputs'][st+'/'+n];assert v['archived_manifest_match']
        b=z.read(v['member']);assert sha(b)==v['sha256'];return b
    old=npz(get('BO',bo,name+'_joint.npz'))
    new=npz(read(ev/(name+'_joint.npz'),j['output_sha256'][name+'_joint.npz']))
    n0=npz(get('BO',bo,name+'_normalization.npz'))
    q=npz(get('BN',bn,name+'_extension_energy.npz'))
    prim=get('BO',bo,'bn_energy.py');assert sha(prim)=='11f2e6aadec7f1997366b50a081bd49e80a4f368b478c41bbec740d629190efa'
    (out/'bn_energy.py').write_bytes(prim);sys.path.insert(0,str(out))
    from bn_energy import build,D
    ids=old['indices'];assert np.array_equal(ids,new['indices']) and np.array_equal(ids,q['indices'])
    m,d=old['coefficient'].shape;assert (m,d)==((139,119) if p else (141,121))
    assert all(int(i)>p and int(i)%2==p for i in ids)
    r['status']='REBUILDING_BN_SIGNED_ENERGY';save()
    A,_=build([p]+list(map(int,ids)),p)
    lo=np.array([[x.l for x in row] for row in A],object);hi=np.array([[x.h for x in row] for row in A],object);del A
    assert lo.shape==hi.shape==(m,m) and np.all(lo<=hi) and np.array_equal(lo,lo.T) and np.array_equal(hi,hi.T)
    oldlo=obj(q['lo']);oldhi=obj(q['hi']);ds=int(q['scale'])
    assert ds==D
    contained=bool(np.all(oldlo<=lo) and np.all(hi<=oldhi))
    equal=bool(np.array_equal(lo,oldlo) and np.array_equal(hi,oldhi))
    overlap=bool(np.all(lo<=oldhi) and np.all(oldlo<=hi))
    r['signed_energy']={'entries':m*m,'all_24_prime_powers':True,'literal_intervals':equal,'regenerated_inside_original':contained,'interval_overlap':overlap,'scale':str(D),'max_width':str(F(max(int(x) for x in (hi-lo).flat),D))}
    np.savez_compressed(out/'signed-energy-replay.npz',lo=strs(lo),hi=strs(hi),scale=str(D),indices=ids)
    r['status']='BN_ENERGY_RECONSTRUCTED';save()
    assert contained, 'original BN enclosure not independently recovered; stop before lift transfer'
    # Verify literal original normalizer and coefficient product, and attach
    # new exact lift via the SAME archived rational triangular Z.
    s=int(old['scale'])**2;assert int(new['scale'])**2==s
    B=obj(old['coefficient']);B1=obj(new['coefficient']);Z=obj(n0['Z']);zs=int(n0['scale'])
    C=obj(n0['coefficient']);cs=int(n0['coefficient_scale']);assert cs==s*zs
    assert Z.shape==(d,d) and all(int(Z[i,i])>0 for i in range(d)) and all(int(Z[i,k])==0 for i in range(d) for k in range(i+1,d))
    assert np.array_equal(C,B@Z.T)
    C1=B1@Z.T
    en=F(str(new['coefficient_error']));eo=F(str(old['coefficient_error']))
    transferred=norm(B1-B,s)+en
    assert transferred==F(j['joint']['transferred_radius'])
    nZf=norm(Z,zs);nZ=op(Z,zs);assert nZ<=nZf
    # Bound the actual coefficient difference after the fixed map, not
    # merely the unnormalized difference times a loose Frobenius bound.
    c_diff=norm(C1-C,cs);ec_old=F(str(n0['coefficient_error']))
    ec=min(c_diff+en*nZ,transferred*nZ)
    # The archived signed-energy interval contains the independent replay.
    # Recompute relative energy enclosure on original B and original Z.
    M=(oldlo+oldhi)//2;rad=np.maximum(M-oldlo,oldhi-M);T=B.T@M@B;den=s*s*D;S=zs
    E=T*S//den;rounding=norm(T*S-E*den,S*den)
    eb=transferred;b=norm(B,s)
    eta=rounding+norm(M,D)*(2*b*eb+eb*eb)+norm(rad,D)*(b+eb)**2
    Q=Z@E@Z.T;rel0=F(rows(Q-S**3*np.eye(d,dtype=object)),S**3)
    rel=rel0+eta*nZ*nZ
    # Additional direct normalized bound (may be looser). Both are valid.
    bC=norm(C,cs);T2=C.T@M@C;E2=T2*S//(cs*cs*D)
    eta2=norm(T2*S-E2*(cs*cs*D),S*cs*cs*D)+norm(M,D)*(2*bC*ec+ec*ec)+norm(rad,D)*(bC+ec)**2
    rel2=F(rows(E2-S*np.eye(d,dtype=object)),S)+eta2
    rel=min(rel,rel2)
    rel_old=F(str(n0['relative_error']))
    r['normalization']={'literal_original_coefficient_product':'PASS','normalizer_invertible':'PASS','original_normalized_radius':str(ec_old),'transferred_normalized_radius':str(ec),'original_radius_sufficient':ec<=ec_old,'radius_ratio_diagnostic':float(ec/ec_old),'normalizer_frobenius_diagnostic':float(nZf),'normalizer_operator_upper_diagnostic':float(nZ),'original_relative_error':str(rel_old),'replayed_relative_error':str(rel),'original_relative_error_sufficient':rel<=rel_old,'relative_error_diagnostic':float(rel),'direct_center_difference':str(c_diff),'unchanged_trial_coordinates':True}
    np.savez_compressed(out/'normalization-transfer.npz',coefficient=strs(C),coefficient_scale=str(cs),coefficient_error=str(ec),Z=strs(Z),scale=str(zs),relative_error=str(rel),indices=ids)
    passed=ec<=ec_old and rel<=rel_old
    r.update(status='PASS_LITERAL_NORMALIZATION_TRANSFER' if passed else 'PASS_NORMALIZATION_REVISED_ALLOWANCE',output_sha256={n:sha((out/n).read_bytes()) for n in ('signed-energy-replay.npz','normalization-transfer.npz','bn_energy.py')},remaining=['corrector coefficient and exact moment-chain replay','action/tail and source/form review']+([] if passed else ['propagate any increased normalized coefficient or energy allowance through dependent certificates']))
    save();print('normalization',name,'coefficient radius ratio',float(ec/ec_old),'relative energy error',float(rel),'status',r['status'],flush=True);assert rel<F(1,100)
except Exception as exc:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
