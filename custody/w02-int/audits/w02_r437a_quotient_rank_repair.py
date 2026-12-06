"""R4.37a: repair the odd quotient-rank left inverse using the frozen
R4.37 enclosure. High precision proposes only; all acceptance uses exact
integer/rational arithmetic. No change to the physical trial or enclosure.
"""
import hashlib,json,io,sys
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
import mpmath as mp
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p,h,git=False):
    b=p.read_bytes();assert (blob(b) if git else sha(b))==h,p;return b
def obj(a):return np.vectorize(int,otypes=[object])(a)
def strs(a):return np.array(a,dtype=str)
def sqrtup(x,g=10**150):
    assert x>=0
    q=isqrt(x.numerator*g*g//x.denominator)
    return F(q+(F(q*q,g*g)<x),g)
def op(a,s):
    g=a.T@a
    return sqrtup(F(max(sum(abs(int(x)) for x in row) for row in g),s*s))
r={'status':'INCOMPLETE','scope':'repair of frozen odd constraint quotient left-inverse certificate; inherited synthesis coefficient enclosure radii','promotion':'WITHHELD','standing_conditional_index':203,'candidate_conditional_index':202,'attempts':[]}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
save()
try:
    old=root/'custody/w02-int/r437-trial-quotient-rank/odd'
    rec=json.loads(read(old/'result.json','70187a23e970be413547e0cf402e656eeba12ff4',True))
    assert rec['last_status']=='STOP_QUOTIENT_RANK' and rec['output_sha256']=='3d05408221fd3d1c395bbec581784c15d245bf97a16138018fb444e945763c40'
    with np.load(io.BytesIO(read(old/'quotient-rank.npz',rec['output_sha256'])),allow_pickle=False) as z:
        H=obj(z['center']);S=int(z['scale']);err=F(str(z['error']));l0=obj(z['left_inverse']);ls0=int(z['left_scale']);idx=z['indices'].copy()
        assert err==F(rec['constraint_radius'])
        assert H.shape==(119,33) and S==10**90 and l0.shape==(33,119)
    m,n=H.shape;I=np.eye(n,dtype=object)
    res0=op(l0@H-ls0*S*I,ls0*S);ln0=op(l0,ls0)
    r.update(status='FROZEN_ENCLOSURE_AUTHENTICATED',center_sha256=rec['output_sha256'],old_residual_diagnostic=float(res0),old_uncertainty_charge_diagnostic=float(ln0*err),constraint_radius_diagnostic=float(err))
    save()
    # Exact integer Gram, followed by arbitrary-precision inversion proposal.
    # Scaling by the physical center scale is necessary: L=(H^T H)^-1 H^T*S.
    G=H.T@H
    for dps in (100,180,300):
        with mp.workdps(dps):
            a=mp.matrix([[mp.mpf(int(G[i,j]))/(mp.mpf(S)**2) for j in range(n)] for i in range(n)])
            h=mp.matrix([[mp.mpf(int(H[i,j]))/S for j in range(n)] for i in range(m)])
            try:
                L=mp.inverse(a)*h.T
            except (ZeroDivisionError,ValueError) as e:
                r['attempts'].append({'decimal_precision':dps,'proposal_failure':str(e)});save();continue
            ls=10**(dps-15)
            l=np.array([[int(mp.nint(L[i,j]*ls)) for j in range(m)] for i in range(n)],dtype=object)
        R=l@H-ls*S*I
        res=op(R,ls*S);ln=op(l,ls);charge=ln*err;total=res+charge
        attempt={'decimal_precision':dps,'left_scale':str(ls),'residual':str(res),'left_inverse_norm':str(ln),'uncertainty_charge_diagnostic':float(charge),'charged_residual_diagnostic':float(total),'pass':total<1}
        r['attempts'].append(attempt);save()
        print('precision',dps,'residual',float(res),'uncertainty',float(charge),'total',float(total),flush=True)
        if total<1:
            dest=out/'quotient-rank-repaired.npz'
            np.savez_compressed(dest,center=strs(H),scale=str(S),error=str(err),left_inverse=strs(l),left_scale=str(ls),residual=str(res),charged=str(total),indices=idx)
            # Independently check a rational row/column bound on the same residual.
            nr=max(sum(abs(int(x)) for x in row) for row in R)
            nc=max(sum(abs(int(x)) for x in row) for row in R.T)
            res2=sqrtup(F(nr*nc,(ls*S)**2))
            assert res2+charge<1
            # Authenticate permanent even receipt; both remain conditional.
            even=json.loads(read(root/'even-evidence/custody/w02-int/r437-trial-quotient-rank/even/result.json','f0ad2d4884afa4f5101caece615a40899be9472b',True))
            assert even['status']=='PASS_TRIAL_QUOTIENT_RANK' and even['verified_rank']==5
            r.update(status='PASS_BILATERAL_TRIAL_QUOTIENT_RANK',verified_ranks={'odd':33,'even':5},charged_residual=str(total),independent_residual=str(res2),output_sha256=sha(dest.read_bytes()),remaining=['independent derivation of original coefficient enclosure radii','directed action and tail chain including moment cancellation','signed source identity and form-domain review'])
            save();break
    else:
        r['status']='STOP_HIGH_PRECISION_QUOTIENT_RANK';save()
        raise AssertionError('no exact charged residual below one')
    print(json.dumps({k:v for k,v in r.items() if k not in ('charged_residual','attempts')},indent=2),flush=True)
except Exception as e:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(e),traceback=traceback.format_exc());save();raise
