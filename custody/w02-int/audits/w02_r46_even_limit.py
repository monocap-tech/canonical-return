"""R4.6 zero-transport limit and fixed-subspace budget gate.
No physical inverse solves, no new action, no continuous or exact sign claim.
"""
import hashlib,io,json,sys
from pathlib import Path
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize_scalar
root=Path.cwd();out=root/'custody/w02-int/r46-even-limit';out.mkdir(parents=True,exist_ok=True)
ev=root/'metric-evidence/custody/w02-int/r45-even-metric'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def sym(a):return (a+a.T)/2
def read(p,h):
    b=p.read_bytes();assert sha(b)==h,p;return b
def load(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
r={'status':'INCOMPLETE','scope':'zero-transport sampled ceiling and frozen-subspace error budget diagnostics only','conditional_index':203}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
save()
try:
    raw=(ev/'result.json').read_bytes();assert blob(raw)=='dc11c22a5aaa2e21f903e7638fcf517dac97853c'
    receipt=json.loads(raw);assert receipt['status']=='PASS_SCREEN' and receipt['columns']==307
    assert receipt['new_solves']==32 and receipt['old_control_solves']==1
    z=load(read(ev/'sampled-expanded-even-metric.npz','3249ff2aab06f9907c009668b881e14cfacbf29554c6137f64bcf09079fa0076'))
    assert receipt['gram_sha256']=='3249ff2aab06f9907c009668b881e14cfacbf29554c6137f64bcf09079fa0076'
    p=load(read(ev/'joint-even-proposal.npz','49ab658bd4ee6232f8b30eeed3b151eba23942e2fd125ffd40ea085756cde329'))
    assert receipt['proposal_sha256']=='49ab658bd4ee6232f8b30eeed3b151eba23942e2fd125ffd40ea085756cde329'
    G,H2,A,K,D=(z[k] for k in ('G','H2','A','K','D'))
    assert G.shape==H2.shape==(307,307) and A.shape==(121,121) and K.shape==(64,121) and D.shape==(64,64)
    assert all(np.array_equal(x,x.T) for x in (G,H2,A,D))
    mu=F(str(z['mu']));assert mu==F(17,10000);mf=float(mu)
    ea,ek,ed=(float(F(str(z[k]))) for k in ('Aerror','Kerror','Derror'))
    aa=np.array([float(F(str(a))) for a in z['action_allowance']]);assert np.all(aa>0)
    I=np.eye(121);eta=.25
    scale=1/np.sqrt(np.diag(D));assert np.isfinite(scale).all()
    def project(J):
        C=J[185:,185:];cross=J[185:,:185]
        cmin=float(np.linalg.eigvalsh(C)[0]);assert cmin>0
        shift=-np.linalg.solve(C,cross)
        P=sym(J[:185,:185]+cross.T@shift)
        return P,shift,cmin
    def optimize(delta,t,weights=None,charge_energy=True):
        P,V,cm=project(G+delta*(1+t)*H2)
        e0,e1,e2=(ea,ek,ed) if charge_energy else (0.,0.,0.)
        if weights is None:d0=d1=d2=0.
        else:
            assert delta>0 and min(weights)>0 and abs(sum(weights)-1)<1e-12
            d0,d1,d2=(1+1/delta)*aa**2/(mf*np.array(weights))
        pen=np.r_[np.full(48,d1),np.full(16,d2)]
        H=sym(P[121:,121:]/mf-D+np.diag(pen+e1/eta+e2))
        C=P[121:,:121]/mf-K
        he=sym(scale[:,None]*H*scale[None,:]);ev=np.linalg.eigvalsh(he)
        # No artificial ridge in the limit: if the Hessian is not positive,
        # report unresolved rather than claim a maximizer.
        if ev[0]<=0:
            return {'status':'HESSIAN_NOT_POSITIVE','equilibrated_hessian_min':float(ev[0]),'delta':delta},None
        X=-scale[:,None]*np.linalg.solve(he,scale[:,None]*C)
        station=float(np.linalg.norm(H@X+C,2)/max(np.linalg.norm(C,2),1e-300))
        assert station<1e-7,station
        Z=np.vstack([I,X])
        E=sym(A-(e0+e1*eta+d0)*I+K.T@X+X.T@K+X.T@D@X-X.T@np.diag(pen+e1/eta+e2)@X)
        L=sym(E-Z.T@P@Z/mf)
        # Completion-of-square value independent of expanded contraction.
        L2=sym(A-(e0+e1*eta+d0)*I-P[:121,:121]/mf-C.T@X)
        diff=float(np.linalg.norm(L-L2,2));assert diff<1e-7,diff
        vals,Q=np.linalg.eigh(L)
        rep={'status':'PASS_SAMPLED_OPTIMUM','delta':delta,'t':t,'charged_energy':charge_energy,
             'constraint_min':cm,'equilibrated_hessian_min':float(ev[0]),'equilibrated_hessian_condition':float(ev[-1]/ev[0]),
             'stationarity_relative':station,'square_completion_difference':diff,
             'proxy4':float(vals[-4]),'proxy5':float(vals[-5]),'proxy8':float(vals[-8]),
             'positive_count':int(sum(vals>0)),'above_1e-4':int(sum(vals>1e-4))}
        return rep,(X,Q[:,::-1],vals[::-1],V@Z,L)
    old=receipt['selected'];X=p['X'];q=p['Q'];assert X.shape==(64,121) and q.shape==(121,121)
    assert np.max(abs(q.T@q-I))<1e-8
    # Reconstruct frozen charged comparison exactly in its own sampled
    # coordinates; no attempt to reproduce the historical ridge policy.
    P,V,_=project(G+old['delta']*(1+old['t'])*H2)
    d0,d1,d2=(1+1/old['delta'])*aa**2/(mf*np.array(old['weights']))
    pen=np.r_[np.full(48,d1),np.full(16,d2)]
    Z=np.vstack([I,X]);L=sym(A-(ea+ek*eta+d0)*I+K.T@X+X.T@K+X.T@D@X-X.T@np.diag(pen+ek/eta+ed)@X-Z.T@P@Z/mf)
    control=float(np.max(abs(np.linalg.eigvalsh(L)[::-1]-p['eigenvalues'])))
    assert control<1e-8,control
    r.update(status='CONTROL_PASS',frozen_spectrum_control=control)
    save()
    limit,trial=optimize(0.,0.,None,True)
    center,central_trial=optimize(0.,0.,None,False)
    r.update(status='LIMIT_EVALUATED',zero_transport=limit,unbounded_error_free_center=center)
    if trial is None or central_trial is None:
        r.update(status='STOP_HESSIAN',disposition='inspect sampled Hessian and source coherence; no finite sampled optimum asserted')
        save();print(json.dumps(r,indent=2),flush=True);sys.exit(0)
    X,Q,vals,V,L=trial
    dst=out/'zero-limit-proposal.npz'
    np.savez_compressed(dst,X=X,Q=Q,eigenvalues=vals,shift=V,L=L)
    r['limit_proposal_sha256']=sha(dst.read_bytes());save()
    # Budget diagnostic on a *fixed* ideal five-dimensional subspace and
    # exact same ideal shift. Do not re-solve or optimize physical columns.
    q=Q[:,:5];x=X@q;v=V@q;zq=np.vstack([q,x,v])
    L0=sym(q.T@L@q);T=sym(zq.T@H2@zq)/mf
    mats=[q.T@q,x[:48].T@x[:48],x[48:].T@x[48:]]
    # For fixed direction 5, optimal scalar Young weights and delta give
    # an optimistic diagnostic for the cost of the action budget.
    e=float(sum(a*np.linalg.norm(y[:,-1]) for a,y in zip(aa,(q,x[:48],x[48:]))))
    b=e*e/mf;ar=float(T[-1,-1]);assert b>=0 and ar>=0
    r['fixed_fifth']={'zero_limit_value':float(L0[-1,-1]),'best_scalar_action_budget':b,
        'inverse_square_cost':ar,'optimistic_transport_loss':b+2*np.sqrt(ar*b),
        'optimistic_current_value':float(L0[-1,-1]-b-2*np.sqrt(ar*b))}
    # Fixed five-dimensional matrix with valid positive weights (for the
    # sampled algebra only). Select Frobenius-based weights, scalar delta
    # optimized in log-space; budget multiplier is hypothetical, not a
    # promise that a particular spectral cutoff realizes it.
    weights=aa*np.array([np.linalg.norm(y,'fro') for y in (q,x[:48],x[48:])])
    assert np.all(weights>0);weights/=sum(weights)
    B=sum(a*a/w*m for a,w,m in zip(aa,weights,mats))/mf
    t=.25
    def margin(f,logd):
        delta=np.exp(logd)
        return float(np.linalg.eigvalsh(sym(L0-delta*(1+t)*T-(1+1/delta)*f*f*B))[0])
    def best(f):
        if f==0:return float(np.linalg.eigvalsh(L0)[0]),0.
        o=minimize_scalar(lambda d:-margin(f,d),bounds=(-25.,8.),method='bounded',options={'xatol':1e-9})
        assert o.success
        return -float(o.fun),float(np.exp(o.x))
    current,delta=best(1.)
    r['fixed_five_budget']={'weights':weights.tolist(),'current_margin':current,'current_delta':delta,'zero_budget_margin':float(np.linalg.eigvalsh(L0)[0])}
    if limit['proxy5']<=0:
        r['disposition']='TARGET_NEW_CORRECTORS: even the sampled zero-transport, zero-action-charge optimum has fewer than five strict positive directions; tail-only refinement at frozen centers cannot fix this model'
    elif limit['proxy5']<1e-4:
        r['disposition']='NEAR_ZERO_LIMIT: fifth sampled margin positive but below previous 1e-4 proposal threshold; target correction capacity and quantify hypothetical budget before directed extension'
    else:
        r['disposition']='BUDGET_GATE: five credible sampled directions in zero-transport limit; quantify hypothetical action-budget contraction before choosing directed tail extension or additional correctors'
    if limit['proxy5']>0:
        if current>0:lo=1.
        else:
            lo,hi=0.,1.
            for _ in range(45):
                m=(lo+hi)/2
                if best(m)[0]>0:lo=m
                else:hi=m
        r['fixed_five_budget']['hypothetical_positive_budget_fraction']=lo
        r['fixed_five_budget']['required_budget_reduction_factor']=1/lo if lo>0 else None
        r['fixed_five_budget']['sample_at_half_budget']=best(.5)[0]
    np.savez_compressed(out/'fixed-five-budget.npz',Q=q,X=x,shift=v,L0=L0,H2cost=T,action_budget=B,weights=weights)
    r['budget_sha256']=sha((out/'fixed-five-budget.npz').read_bytes());r['status']='PASS_LIMIT_SCREEN'
    save();print(json.dumps(r,indent=2),flush=True)
except Exception as ex:
    r.update(error=repr(ex));save();raise
