"""Reconcile sampled M Gram shards and screen the full joint odd bank.
No directed continuous inverse certificate or positivity admission."""
import hashlib,json,sys
from pathlib import Path
import numpy as np
from fractions import Fraction as F
src,out=map(Path,sys.argv[1:]);out.mkdir(parents=True,exist_ok=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):
    with np.load(p,allow_pickle=False) as a:return {k:a[k] for k in a.files}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
r={'status':'INCOMPLETE','scope':'sampled M inverse Gram and joint proposal only; no sign or rank admission'}
save()
try:
    gs=[];us=[];receipts=[];base=None
    for i in range(4):
        p=src/f'w02-int-r32b-{i}'
        q=json.loads((p/'result.json').read_text())
        assert q['status']=='PASS_SHARD' and q['action_int64_little_endian_sha256']=='1f651dc8f79bf35dff06bd201a73143ef2cf8d8712fe66de5a007adfce40ef2f'
        lo,hi=623*i//4,623*(i+1)//4
        assert q['lo']==lo and q['hi']==hi and q['cells']==65536 and q['completed']==hi-lo
        assert sha(p/'metric-shard.npz')==q['metric_sha256'] and sha(p/'model.npz')==q['model_sha256']
        g=load(p/'metric-shard.npz');m=load(p/'model.npz')
        assert int(g['lo'])==lo and int(g['hi'])==hi and g['G'].shape==(623,hi-lo)
        assert len(g['residual'])==hi-lo and max(g['residual'])<2e-9
        if base is None:base=m
        else:
            assert set(m)==set(base)
            assert all(np.array_equal(m[k],base[k]) for k in m)
        uu=[]
        for part in q['response_parts']:
            f=p/part['file'];assert sha(f)==part['sha256']
            v=np.load(f,allow_pickle=False);assert v.shape[0]==65536;uu.append(v)
        u=np.column_stack(uu);assert u.shape==(65536,hi-lo)
        gs.append(g['G']);us.append(u);receipts.append({'shard':i,'lo':lo,'hi':hi,'max_residual':q['max_residual'],'metric_sha256':q['metric_sha256'],'model_sha256':q['model_sha256']})
    G=np.column_stack(gs);U=np.column_stack(us);del us
    asym=float(np.linalg.norm(G-G.T,2));G=(G+G.T)/2
    H2=U.T@U*(4/65536);H2=(H2+H2.T)/2;del U
    assert np.isfinite(G).all() and np.isfinite(H2).all() and asym<1e-4
    # Save the reusable sampled bank before any proposal selection.
    bank=out/'sampled-metric-bank.npz';np.savez_compressed(bank,G=G,H2=H2,**base)
    r.update(status='GRAM_ATTACHED',shards=receipts,gram_asymmetry=asym,gram_sha256=sha(bank),columns=623)
    save()
    A,K,D,Xg=(base[k] for k in ('A','K','D','Xg'))
    mu=53/10000;ea=float(base['head_error']);d0=float(base['delta']);t0=float(base['t'])
    bounds=base['bounds'];allow=base['allowances'];w0=base['weights']
    assert len(bounds)==len(allow)==len(w0)==22 and bounds[0,0]==0 and bounds[-1,1]==503
    eye=np.eye(119);scale=1/np.sqrt(np.diag(D))
    def project(gamma):
        J=G+gamma*H2
        C=J[503:,503:];cross=J[503:,:503]
        ev=np.linalg.eigvalsh(C);assert ev[0]>0
        shift=-np.linalg.solve(C,cross)
        P=J[:503,:503]+cross.T@shift;P=(P+P.T)/2
        return P,shift,float(ev[0])
    def penalty(delta,w):
        d=np.empty(503)
        for (lo,hi),a,b in zip(bounds,allow,w):d[lo:hi]=(1+1/delta)*a*a/(mu*b)
        return d
    def report(P,X,delta,t,w,shift,name):
        Z=np.vstack([eye,X]);J=Z.T@P@Z
        e=A+K.T@X+X.T@K+X.T@D@X
        C=e-J/mu-Z.T@(penalty(delta,w)[:,None]*Z)-ea*eye
        C=(C+C.T)/2;v,Q=np.linalg.eigh(C)
        rec={'name':name,'delta':delta,'t':t,'proxy32':float(v[-32]),'proxy33':float(v[-33]),'proxy40':float(v[-40]),
            'positive_proxy_count':int(sum(v>0)),'above_1e-6':int(sum(v>1e-6)),
            'corrector_norm':float(np.linalg.norm(X,2))}
        return rec,(X,Q[:,::-1],v[::-1],shift@Z,w)
    reports=[];proposals=[]
    for delta in sorted(set(d0*k for k in (.25,1,4))):
        for t in sorted(set(t0*k for k in (.5,1,2))):
            P,shift,cmin=project(delta*(1+t))
            for wname,w in [('inherited',w0),('balanced',np.maximum(allow,1e-30)/sum(np.maximum(allow,1e-30)))]:
                diag=penalty(delta,w)
                H=P[119:,119:]/mu-D+np.diag(diag[119:])
                B=P[119:,:119]/mu-K
                he=scale[:,None]*H*scale[None,:];he=(he+he.T)/2
                be=scale[:,None]*B;v,V=np.linalg.eigh(he);top=max(1,float(abs(v).max()))
                for rel in (1e-6,1e-9):
                    ridge=max(rel*top,-float(v[0])+rel*top)
                    X=-scale[:,None]*(V@((V.T@be)/(v[:,None]+ridge)))
                    rec,pr=report(P,X,delta,t,w,shift,wname+'_'+str(rel));rec['constraint_metric_min']=cmin
                    reports.append(rec);proposals.append(pr)
    P,shift,cmin=project(d0*(1+t0));rec,pr=report(P,Xg,d0,t0,w0,shift,'galerkin_control')
    reports.append(rec);proposals.append(pr)
    idx=max(range(len(reports)),key=lambda i:(reports[i]['above_1e-6'],reports[i]['proxy33'],reports[i]['proxy32']))
    X,Q,v,shift,w=proposals[idx]
    p=out/'joint-metric-proposal.npz';np.savez_compressed(p,X=X,Q=Q,eigenvalues=v,shift=shift,weights=w)
    r.update(status='PASS_SCREEN',selected=reports[idx],reports=reports,proposal_sha256=sha(p),
        disposition='sampled proposal only; actual continuous representation, inverse residual and exact rank acceptance pending')
    save();print(json.dumps(r['selected'],indent=2),flush=True)
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
