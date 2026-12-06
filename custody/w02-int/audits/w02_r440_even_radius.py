"""R4.40 tighten the even BO coefficient enclosure without changing any
trial coordinate, using projected KKT residuals and stacked-block norms.
R4.38a verified the exact KKT system enclosure and its residual; R4.39
reproduced the original signed energy. This is a narrower a posteriori
enclosure on the same true solution, not a new constrained solve.
"""
import hashlib,io,json,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','scope':'even normalized coefficient radius repair on frozen BO KKT system and map; inherited directed scalar model','promotion':'WITHHELD','standing_conditional_index':203,'candidate_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(f,h,git=False):
    b=f.read_bytes();assert (blob(b) if git else sha(b))==h,f;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def obj(a):return np.vectorize(int,otypes=[object])(a)
def strs(a):return np.array(a,dtype=str)
def sqrtup(q,g=10**150):
    assert q>=0
    t=isqrt(q.numerator*g*g//q.denominator)
    return F(t+(F(t*t,g*g)<q),g)
def norm(a,s=1):
    v=sum(int(x)**2 for x in a.flat);t=isqrt(v);return F(t+(t*t<v),s)
def rows(a):return max(sum(abs(int(v)) for v in row) for row in a)
def op(a,s):
    G=a@a.T if a.shape[0]<=a.shape[1] else a.T@a
    return min(norm(a,s),sqrtup(F(rows(G),s*s)))
save()
try:
    e=root/'custody/w02-int/r439-normalization/even'
    er=json.loads(read(e/'result.json','ba3cadb59eeaddb13308c3098fd234258df3e7ab',True))
    assert er['status']=='PASS_NORMALIZATION_REVISED_ALLOWANCE' and er['normalization']['original_relative_error_sufficient'] and er['signed_energy']['literal_intervals']
    ev=root/'joint-evidence/custody/w02-int/r438-bo-lift-replay/even'
    jr=json.loads(read(ev/'result.json','eedfc213510376e168fc7665354ec0bfea89cb65',True))
    assert jr['status']=='PASS_BO_JOINT_REPLAY_NEW_RADIUS'
    a=npz(read(ev/'even_joint.npz','e1a02a0b72659312bfeeaf586e3ca4b580216318fdb5e3e6d7d4f2f1c41bd97c'))
    raw=b''.join(x.read_bytes() for x in sorted((root/'custody/T1D-archives/parts/CR-INT-T1D-BO-reproducibility.zip').glob('part-*.bin')))
    assert sha(raw)=='de9ed042d12afda71513b8110d0cf10cab84451e20aa4e7546d9dde2dfb54fb4'
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        oldraw=z.read('cr_int_t1d_bo/even_normalization.npz')
        assert sha(oldraw)=='387c5cb78c3a0f4ed93712f937a8131bb70473ef079a86ac95b2e4d5ff016adb'
        old=npz(oldraw)
    P,R,Y,X,C,B=map(lambda k:obj(a[k]),('P','rhs','Y','X','C','coefficient'))
    S=int(a['scale']);assert S==10**80 and C.shape==(121,20) and X.shape==(24,121)
    m=20;d=121;t=X[:m];I=np.eye(m+4,dtype=object)
    assert P.shape==Y.shape==(24,24) and R.shape==X.shape
    assert np.array_equal(B,np.vstack([np.eye(d,dtype=object)*S*S-C@t,t*S]))
    ec,ed,ek,ej,em=[F(str(a[k])) for k in ('Cerror','Derror','Kerror','Jerror','Merror')]
    assert min(ec,ed,ek,ej,em)>=0
    # True KKT P and R differ from centers by these certified Frobenius bounds.
    ep=ed+4*ek;re=ej+2*em
    defect=Y@P-S*S*I
    residual=P@X-R*S
    rhoF=norm(defect,S*S)+norm(Y,S)*ep
    assert rhoF==F(str(a['rho'])) and rhoF<F(1,2)
    deltaF=norm(Y,S)*(norm(residual,S*S)+ep*norm(X,S)+re)/(1-rhoF)
    assert deltaF==F(str(a['delta']))
    # E = X_true-X. E=-Y(P_true X-R_true)+(I-Y P_true)E.
    # Bound E in Frobenius norm, but use sharper operator norms on left
    # factors. Then project to the first 20 rows (the actual lift variables).
    rho=op(defect,S*S)+op(Y,S)*ep;assert rho<1
    b=norm(residual,S*S)+ep*norm(X,S)+re
    delta=op(Y,S)*b/(1-rho)
    rhot=op(defect[:m],S*S)+op(Y[:m],S)*ep
    dt=min(delta,op(Y[:m],S)*b+rhot*delta)
    # The coefficient error is the stacked vector [-C_true E_t; E_t]
    # plus [- (C_true-C) t;0]. Orthogonal stacking yields sqrt(1+||C_true||^2).
    cn=op(C,S)+ec
    eb=sqrtup(1+cn*cn)*dt+ec*norm(t,S)
    eb=min(eb,F(str(a['coefficient_error'])))
    Z=obj(old['Z']);zs=int(old['scale']);CS=int(old['coefficient_scale'])
    assert CS==S*S*zs
    C0=obj(old['coefficient']);C1=B@Z.T
    diff=norm(C1-C0,CS)
    nZ=op(Z,zs)
    new=diff+eb*nZ
    oldrad=F(str(old['coefficient_error']))
    previous=F(er['normalization']['transferred_normalized_radius'])
    passed=new<=oldrad
    r.update(status='PASS_ORIGINAL_EVEN_RADIUS' if passed else 'STOP_RADIUS_STILL_REVISED',
        original_radius=str(oldrad),previous_transferred_radius=str(previous),tightened_transferred_radius=str(new),radius_ratio_diagnostic=float(new/oldrad),
        original_joint_radius=str(a['coefficient_error']),tightened_joint_radius=str(eb),tightened_joint_ratio_diagnostic=float(eb/F(str(a['coefficient_error']))),
        original_KKT_residual=str(rhoF),tightened_KKT_residual=str(rho),full_solution_error=str(delta),projected_solution_error=str(dt),
        literal_normalized_center_difference=str(diff),normalizer_operator_upper=str(nZ),original_energy_allowance_sufficient=True,
        original_trial_coordinates_unchanged=True,remaining=['corrector coefficient and exact moment-chain replay','directed action and tail acceptance','signed source identity and form-domain review']+([] if passed else ['propagate revised even normalized coefficient allowance']))
    np.savez_compressed(out/'even-normalization-radius.npz',coefficient=strs(C0),coefficient_scale=str(CS),coefficient_error=str(new),historical_radius=str(oldrad),indices=a['indices'])
    r['output_sha256']=sha((out/'even-normalization-radius.npz').read_bytes())
    save();print('R4.40 normalized radius ratio',r['radius_ratio_diagnostic'],'joint ratio',r['tightened_joint_ratio_diagnostic'],r['status'],flush=True)
    assert passed
except Exception as exc:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
