"""R3.0 actual signed-energy bank screen. Numerical response is proposal only.
Exact finite energy bounds on eight selected directions, NOT infinite Schur sign."""
import sys,json,hashlib
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
p=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def obj(a):return np.vectorize(int,otypes=[object])(a)
def norm(a,s):
    q=sum(int(x)**2 for x in a.flat);r=isqrt(q)
    return F(r+(r*r<q),s)
def dyadic(a):
    b=[float(x).as_integer_ratio() for x in a.flat];s=max(y for x,y in b)
    return np.array([x*(s//y) for x,y in b],object).reshape(a.shape),s
def fm(a,s):return np.vectorize(lambda x:F(int(x),s),otypes=[object])(a)
def save(r):(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
r={'status':'INCOMPLETE','scope':'finite signed-energy screen only; inherited source assumptions; no Schur lower sign or new rank'}
save(r)
try:
    b=(p/'result.json').read_bytes();assert blob(b)=='a532b10186e270f9fab142bc2e83bdf704bd9971'
    prev=json.loads(b);assert prev['status']=='PASS' and prev['direct']['support']==507
    b=(p/'direct-energy.npz').read_bytes()
    assert sha(b)==prev['output_sha256']=='b67bfaa2533321a3b39add941f3652f1ba11e150ed4b5a7848b7cb7a96d2da6d'
    import io
    with np.load(io.BytesIO(b),allow_pickle=False) as z:a={k:z[k] for k in z.files}
    assert len(a['indices'])==507 and all(int(k)>1 and int(k)%2 for k in a['indices'])
    names=['K','D','kernel_K','kernel_Dcross','kernel_Dnew']
    sizes=[(368,119),(368,368),(16,119),(16,368),(16,16)]
    mats={};scales={};errs={}
    for k,shape in zip(names,sizes):
        mats[k]=obj(a[k]);scales[k]=int(a[k+'_scale']);errs[k]=F(str(a[k+'_error']))
        assert mats[k].shape==shape and scales[k]>0 and errs[k]>=0
        assert errs[k]==F(prev['direct']['radii'][k])
    assert np.array_equal(mats['D'],mats['D'].T) and np.array_equal(mats['kernel_Dnew'],mats['kernel_Dnew'].T)
    # Exact common denominator; direct compression source uses same scale.
    assert len(set(scales.values()))==1
    s=scales['D'];K=np.vstack([mats['K'],mats['kernel_K']])
    D=np.block([[mats['D'],mats['kernel_Dcross'].T],[mats['kernel_Dcross'],mats['kernel_Dnew']]])
    eK=errs['K']+errs['kernel_K'];eD=errs['D']+2*errs['kernel_Dcross']+errs['kernel_Dnew']
    assert K.shape==(384,119) and D.shape==(384,384)
    # Conversion of ratio before float avoids integer overflow. Proposals only.
    k=np.vectorize(lambda x:float(F(int(x),s)),otypes=[float])(K)
    d=np.vectorize(lambda x:float(F(int(x),s)),otypes=[float])(D)
    assert np.isfinite(k).all() and np.isfinite(d).all()
    assert np.all(np.diag(d)>0)
    scale=1/np.sqrt(np.diag(d));de=(scale[:,None]*d)*scale[None,:]
    ev,V=np.linalg.eigh((de+de.T)/2);ke=scale[:,None]*k
    candidates=[]
    for rel in (1e-6,1e-8,1e-10,1e-12,1e-14):
        threshold=max(1e-16,float(ev[-1])*rel);keep=ev>threshold
        assert np.any(keep)
        X=-scale[:,None]*(V[:,keep]@((V[:,keep].T@ke)/ev[keep,None]))
        T=np.eye(119)+k.T@X+X.T@k+X.T@d@X;T=(T+T.T)/2
        val,Q=np.linalg.eigh(T)
        rec={'relative_cutoff':rel,'proposal_rank':int(sum(keep)),'cutoff':threshold,
             'min':float(val[0]),'max':float(val[-1]),'trace':float(np.trace(T)),
             'negative_diagnostic':int(sum(val<0))}
        candidates.append((rec,X,val,Q))
    # Use minimum trace among these proposals, not a claim of optimum.
    rec,X,val,Q=min(candidates,key=lambda x:x[0]['trace'])
    assert np.isfinite(X).all() and np.isfinite(val).all()
    np.savez_compressed(out/'joint-proposal.npz',X=X,Q=Q,eigenvalues=val,equilibrated_D_eigenvalues=ev)
    # Exact eight-column trial; head energy bounded by BO only, not identity.
    q,qs=dyadic(Q[:,:8]);x,xs=dyadic(X@Q[:,:8])
    gram=fm(q.T@q,qs*qs)
    cross=fm(x.T@K@q,xs*s*qs)
    block=fm(x.T@D@x,xs*s*xs)
    center=gram+cross+cross.T+block
    eps=F(22,10**6);nq=norm(q,qs);nx=norm(x,xs)
    err=2*nx*nq*eK+nx*nx*eD
    eye=np.eye(8,dtype=object)
    low=center-eps*gram-err*eye;up=center+eps*gram+err*eye
    assert np.array_equal(low,low.T) and np.array_equal(up,up.T)
    neg=[i for i in range(8) if up[i,i]<0]
    np.savez_compressed(out/'finite-energy-bracket.npz',q=np.array(q,str),qs=str(qs),x=np.array(x,str),xs=str(xs),
        lower=np.array(low,str),upper=np.array(up,str),center=np.array(center,str),radius=str(err),eps=str(eps))
    r.update(status='PASS_SCREEN',head=119,correctors=384,head_eps=str(eps),source_sha256=prev['output_sha256'],
        equilibrated_D_min=float(ev[0]),equilibrated_D_max=float(ev[-1]),
        candidates=[v[0] for v in candidates],selected=rec,
        exact_upper_diagonal=[str(up[i,i]) for i in range(8)],
        negative_upper_candidates=neg,finite_bracket_radius=str(err),
        proposal_sha256=sha((out/'joint-proposal.npz').read_bytes()),
        bracket_sha256=sha((out/'finite-energy-bracket.npz').read_bytes()),
        disposition='STOP for independent source witness audit' if neg else 'no negative upper diagonal witness in eight tested directions; no positivity inference')
    save(r);print(json.dumps({'selected':rec,'negative_upper_candidates':neg},indent=2),flush=True)
except Exception as e:
    r.update(status='FAILED',error=repr(e));save(r);raise
