"""R4.10: second-batch incremental even metric and limiting comparison.
Sampled proposal only; no continuous inverse or sign admission.
"""
import csv,hashlib,io,json,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
from scipy.fft import idct,fft,ifft
from scipy.sparse.linalg import LinearOperator,cg
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def f(a):return np.vectorize(lambda x:float(F(str(x))),otypes=[float])(a)
def matrix(a,k,s='scale'):return np.vectorize(lambda x:float(F(int(x),int(a[s]))),otypes=[float])(a[k])
def sqrtup(x,g=10**40):
    assert x>=0
    q=isqrt(x.numerator*g*g//x.denominator)
    return F(q+(F(q*q,g*g)<x),g)
r={'status':'INCOMPLETE','scope':'sampled even retained metric and joint trial only','conditional_index':203}
save()
try:
    inv=root/'inventory-evidence/custody/w02-int/r40-even-inventory'
    raw=(inv/'result.json').read_bytes();assert blob(raw)=='7f088790f9ff23bf09030307c25f8d0ab46ea29b'
    receipt=json.loads(raw);assert receipt['status']=='PASS_INVENTORY' and receipt['corrector_columns']==48
    raw=(inv/'inventory.json').read_bytes();assert sha(raw)==receipt['inventory_sha256']=='6e0300c75bb6051802531476237ac625951202fff9239d17fbd9e8d6b2bc7848'
    inventory={(a['stage'],a['member']):a for a in json.loads(raw)}
    zs={}
    for stage in ('BK','BO','BP','BU','CA'):
        ps=sorted((root/'custody/T1D-archives/parts'/f'CR-INT-T1D-{stage}-reproducibility.zip').glob('part-*.bin'))
        raw=b''.join(p.read_bytes() for p in ps)
        assert len(raw)==receipt['archives'][stage]['bytes'] and sha(raw)==receipt['archives'][stage]['sha256']
        zs[stage]=zipfile.ZipFile(io.BytesIO(raw))
    def load(stage,path):
        a=inventory[(stage,path)];raw=zs[stage].read(path);assert len(raw)==a['bytes'] and sha(raw)==a['sha256']
        with np.load(io.BytesIO(raw),allow_pickle=False) as q:return {k:q[k] for k in q.files}
    pd=load('BK','even/physical_dictionary.npz');ex=load('BK','even/exceptional.npz')
    normal=load('BO','cr_int_t1d_bo/even_normalization.npz')
    ht=load('BO','cr_int_t1d_bo/even_tail.npz')
    bp=load('BP','even_head_full.npz');proj=load('BP','even_projected.npz')
    ca=load('CA','cr_int_t1d_ca/even_combined_projection.npz')
    ct=load('CA','cr_int_t1d_ca/even_merged_tail.npz')
    en=load('CA','cr_int_t1d_ca/even_BQ_energy.npz')
    old=load('CA','cr_int_t1d_ca/bx_full_proposal.npz')
    bu=load('BU','surplus_circle.npz')
    assert int(ca['Yscale'])==int(bp['scale'])==10**12 and int(ca['d0'])==121
    ms=bp['indices'];assert np.array_equal(ms,np.arange(0,16385,2))
    Y=ca['Y'];assert Y.shape==(8193,169) and Y.dtype==np.int64 and np.array_equal(Y[:,:121],bp['Y'])
    assert F(str(ca['head_error']))==F(str(bp['error']))==F(str(proj['head_error']))
    assert F(str(normal['relative_error']))==F(str(proj['eps']))
    def tail(a):
        ii=list(map(int,a['cutoff']));assert ii.count(16384)==1
        return F(str(a['tail'][ii.index(16384)]))
    th,tu=tail(ht),tail(ct)
    assert th==F(str(proj['tail'])) and th>=0 and tu>=0
    ah=F(str(bp['error']))+sqrtup(th);au=F(str(ca['U_error']))+sqrtup(tu)
    eps=F(str(normal['relative_error']));ek=F(str(en['Kerror']));ed=F(str(en['Derror']))
    assert 0<eps<F(1,10**5) and ek>=0 and ed>=0
    mu=F(str(proj['mu']));assert mu==F(17,10000)
    K=matrix(en,'K');D=matrix(en,'D');assert K.shape==(48,121) and D.shape==(48,48)
    D=(D+D.T)/2
    j=pd['indices'];assert len(j)==5081 and len(set(j))==5081 and sum(j==0)==1 and np.all(j%2==0)
    coeff=np.sqrt(pd['weights'].astype(float)/int(pd['weight_scale']))[:,None]*matrix(ex,'E')
    assert coeff.shape==(5081,121)
    rj=old['rj'];alpha_int=old['alpha'];alpha=alpha_int.astype(float)/1e8
    assert len(rj)==1890 and len(set(rj))==1890 and np.all(rj>=0) and np.all(rj%2==0)
    assert not np.intersect1d(j,rj).size and np.all((alpha>0)&(alpha<1))
    assert np.array_equal(alpha_int,bu['alpha'])
    G0=old['G'];assert G0.shape==(291,291) and np.isfinite(G0).all()
    r.update(status='INPUT_PASS',action_sha256=sha(np.ascontiguousarray(Y,dtype='<i8').tobytes()),
        head_allowance=str(ah),corrector_allowance=str(au),head_energy_error=str(eps),Kerror=str(ek),Derror=str(ed),
        head_tail_decimal=float(th),corrector_tail_decimal=float(tu),mu=str(mu))
    save()
    # Even Neumann p_0=1/2; positive p_m=(-1)^(m/2) cos(m*pi*x/4)/sqrt(2).
    # The orthonormal midpoint DCT realizes both normalizations.
    nc=65536;N=2*nc;dx=4/nc;x=-2+(np.arange(nc)+.5)*dx
    B=np.empty((nc,291),order='F')
    for lo in range(0,169,8):
        hi=min(lo+8,169);v=np.zeros((nc,hi-lo));v[ms]=Y[:,lo:hi].astype(float)/1e12
        B[:,lo:hi]=idct(v,type=2,norm='ortho',axis=0)*np.sqrt(nc/4)
    # Check the actual even constant and nonzero Neumann mode conventions.
    for i in (0,17,nc//2,nc-1):
        ph=np.cos(ms*np.pi*(x[i]+2)/4)/np.sqrt(2);ph[0]=.5
        assert np.max(abs(B[i,:169]-ph@(Y.astype(float)/1e12)))<1e-7
    ids=[0,120,121,168];yy=Y[:,ids].astype(float)/1e12
    assert np.max(abs(B[:,ids].T@B[:,ids]*dx-yy.T@yy))<1e-7
    del yy,Y
    # Literal raw TN constraints in the even cosine basis. The constant
    # has 1/sqrt(8) rather than the positive-mode factor 1/2.
    nfft=4*nc;phase0=np.exp(1j*(-np.pi/2+np.pi/nfft)*j)
    factor=np.where(j==0,1/np.sqrt(8),.5)
    for lo in range(0,121,8):
        hi=min(lo+8,121);v=np.zeros((nfft,hi-lo),complex)
        np.add.at(v,j%nfft,coeff[:,lo:hi]*(phase0*factor)[:,None])
        B[:,169+lo:169+hi]=(ifft(v,axis=0)*nfft).real[nc//2:nc//2+nc]
    B[:,-1]=np.cosh(x/2)
    for i in (0,17,nc//2,nc-1):
        direct=(np.cos(j*np.pi*x[i]/8)*factor)@coeff
        assert np.max(abs(B[i,169:290]-direct))<1e-6
    cmin=float(np.linalg.eigvalsh(B[:,169:].T@B[:,169:]*dx)[0]);assert cmin>0
    # Periodic circumference-eight circle: both +/- k carry identical
    # signed arithmetic and surplus multipliers, zero mode exactly once.
    k=(np.fft.fftfreq(N)*N).astype(int)
    pp=[]
    for p in range(2,55):
        if all(p%q for q in range(2,isqrt(p)+1)):
            a=p
            while a<=54:pp.append((a,p));a*=p
    assert len(pp)==24
    ar=sum(2*np.log(p)/np.sqrt(a)*np.cos(np.pi*k*np.log(a)/4) for a,p in pp)
    mult=1+1.2*(7.98-ar)
    for jj,aa in zip(rj,alpha):
        rp=int(jj)//2;rn=(-rp)%N
        assert 0<=rp<N//2
        mult[rp]+=aa/(1-aa)
        if rn!=rp:mult[rn]+=aa/(1-aa)
    assert np.max(abs(mult-mult[(-np.arange(N))%N]))<1e-10
    xx=-4+(np.arange(N)+.5)*8/N;mask=abs(xx)<2
    assert np.allclose(xx[mask],x,atol=1e-14,rtol=0)
    def apply(v,m):
        z=np.zeros(N);z[mask]=v
        return ifft(fft(z)*m).real[mask]
    op=LinearOperator((nc,nc),matvec=lambda v:apply(v,mult),dtype=float)
    pre=LinearOperator((nc,nc),matvec=lambda v:apply(v,1/np.maximum(mult,1)),dtype=float)
    rng=np.random.default_rng(401)
    for _ in range(3):
        v=rng.normal(size=nc);u=rng.normal(size=nc)
        assert abs(v@op.matvec(u)-u@op.matvec(v))<1e-7*max(1,abs(v@op.matvec(u)))
        assert v@op.matvec(v)>0
    md=root/'metric-evidence/custody/w02-int/r45-even-metric'
    ed0=root/'energy-evidence/custody/w02-int/r49-even-energy'
    raw=(md/'result.json').read_bytes();assert blob(raw)=='dc11c22a5aaa2e21f903e7638fcf517dac97853c'
    mr=json.loads(raw);assert mr['status']=='PASS_SCREEN' and mr['columns']==307
    raw=(md/'sampled-expanded-even-metric.npz').read_bytes()
    assert sha(raw)==mr['gram_sha256']=='3249ff2aab06f9907c009668b881e14cfacbf29554c6137f64bcf09079fa0076'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        Gold,H2old=z['G'],z['H2'];aaold=list(map(F,map(str,z['action_allowance'])))
        assert int(z['cells'])==nc and np.array_equal(z['rj'],rj) and np.array_equal(z['alpha'],alpha_int)
        Aold,Kold,Dold=z['A'],z['K'],z['D']
    assert Gold.shape==H2old.shape==(307,307) and np.array_equal(Gold,Gold.T) and np.array_equal(H2old,H2old.T)
    raw=(ed0/'result.json').read_bytes();assert blob(raw)=='1fd561a67765e2ffccbca4594e69165c16389c8e'
    er=json.loads(raw);assert er['status']=='PASS_ATTACHMENT' and er['old_energy_blocks']=='LITERAL_PRESERVED'
    assert er['old_action_file_sha256']==mr['expanded_action_sha256']
    raw=(ed0/'expanded-action.npz').read_bytes()
    assert sha(raw)==er['action_sha256']=='8f4bd0fa6edf14f248077595a0170c5de7e483da385f9dd27e5d5b8d297a9bc7'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        Y=z['Y'];assert Y.shape==(8193,201) and int(z['scale'])==10**12 and np.array_equal(z['indices'],ms)
        assert sha(np.ascontiguousarray(Y[:,:169],dtype='<i8').tobytes())==r['action_sha256']
        assert sha(np.ascontiguousarray(Y[:,:185],dtype='<i8').tobytes())==er['old_action_sha256']
        assert np.array_equal(z['blocks'],[[0,121],[121,169],[169,185],[185,201]])
        action_allow=[F(str(a))+sqrtup(F(str(b))) for a,b in zip(z['finite_error'],z['tail_squared'])]
        assert action_allow[:3]==aaold and action_allow[:2]==[ah,au]
    raw=(ed0/'expanded-energy.npz').read_bytes()
    assert sha(raw)==er['energy_sha256']=='39a639733234d5d792b7cb949e724b4e0060d5f9dcf1dc56e1aa9aa23ce09ece'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        e={k:z[k] for k in ('A','K','D','scale','A_error','K_error','D_error')}
    A,K,D=[matrix(e,k) for k in ('A','K','D')]
    assert A.shape==(121,121) and K.shape==(80,121) and D.shape==(80,80)
    assert np.array_equal(A,Aold) and np.array_equal(K[:64],Kold) and np.array_equal(D[:64,:64],Dold)
    assert np.array_equal(A,A.T) and np.array_equal(D,D.T)
    ea,ek,ed=[F(str(e[k])) for k in ('A_error','K_error','D_error')]
    assert min(ea,ek,ed)>=0
    # Reconstruct first-batch sample columns in the original 307 ordering.
    extra=np.empty((nc,32),order='F')
    for lo in (0,8,16,24):
        v=np.zeros((nc,8));v[ms]=Y[:,169+lo:169+lo+8].astype(float)/1e12
        extra[:,lo:lo+8]=idct(v,type=2,norm='ortho',axis=0)*np.sqrt(nc/4)
    yy=Y[:,169:].astype(float)/1e12
    assert np.max(abs(extra.T@extra*dx-yy.T@yy))<1e-7
    B=np.column_stack([B[:,:169],extra[:,:16],B[:,169:]])
    Vnew=extra[:,16:].copy();del extra,Y,yy
    assert B.shape==(nc,307)
    ctl,info=cg(op,B[:,184],M=pre,rtol=3e-11,maxiter=400);assert info==0
    control=float(np.max(abs(B.T@ctl*dx-Gold[:,184])))
    control2=float(abs(ctl@ctl*dx-H2old[184,184]));assert max(control,control2)<1e-8
    Unew=np.empty_like(Vnew);Wnew=np.empty_like(Vnew);res=[]
    for i in range(16):
        u,info=cg(op,Vnew[:,i],M=pre,rtol=3e-11,maxiter=400)
        rr=float(np.linalg.norm(op.matvec(u)-Vnew[:,i])/np.linalg.norm(Vnew[:,i]));assert info==0 and rr<2e-9
        Unew[:,i]=u;res.append(rr)
        w,info=cg(op,u,M=pre,rtol=3e-11,maxiter=400)
        rr=float(np.linalg.norm(op.matvec(w)-u)/np.linalg.norm(u));assert info==0 and rr<2e-9
        Wnew[:,i]=w;res.append(rr)
        print('second batch inverse and inverse-square',i+1,'/16',flush=True)
    Gc=B.T@Unew*dx;Gn=Vnew.T@Unew*dx;asym=float(np.linalg.norm(Gn-Gn.T,2));Gn=(Gn+Gn.T)/2
    Hc=B.T@Wnew*dx;Hn=Unew.T@Unew*dx;Hn=(Hn+Hn.T)/2
    hcheck=float(np.linalg.norm(Vnew.T@Wnew*dx-Hn,2));assert max(asym,hcheck)<1e-8
    perm=np.r_[np.arange(185),np.arange(307,323),np.arange(185,307)]
    G=np.block([[Gold,Gc],[Gc.T,Gn]])[np.ix_(perm,perm)]
    H2=np.block([[H2old,Hc],[Hc.T,Hn]])[np.ix_(perm,perm)]
    oldpos=np.r_[np.arange(185),np.arange(201,323)]
    assert np.array_equal(G[np.ix_(oldpos,oldpos)],Gold) and np.array_equal(H2[np.ix_(oldpos,oldpos)],H2old)
    del B,Vnew,Unew,Wnew
    bank=out/'sampled-expanded-even-metric.npz'
    np.savez_compressed(bank,G=G,H2=H2,A=A,K=K,D=D,action_allowance=np.array(list(map(str,action_allow))),
        Aerror=str(ea),Kerror=str(ek),Derror=str(ed),mu=str(mu),rj=rj,alpha=alpha_int,cells=nc,oldpos=oldpos,residual=np.array(res))
    r.update(status='GRAM_ATTACHED',columns=323,cells=nc,new_solves=32,old_control_solves=1,
        old_G_control=control,old_H2_control=control2,new_gram_asymmetry=asym,inverse_square_self_check=hcheck,
        max_relative_residual=max(res),gram_sha256=sha(bank.read_bytes()),energy_sha256=er['energy_sha256'],
        expanded_action_sha256=er['action_sha256'],action_allowance_decimal=list(map(float,action_allow)))
    save()
    I=np.eye(121);mf=float(mu);aa=np.array(list(map(float,action_allow)));ef,kf,df=map(float,(ea,ek,ed));eta=.25
    scale=1/np.sqrt(np.diag(D));assert np.isfinite(scale).all()
    def sym(a):return (a+a.T)/2
    def project(J):
        C=J[201:,201:];cross=J[201:,:201];cm=float(np.linalg.eigvalsh(C)[0]);assert cm>0
        shift=-np.linalg.solve(C,cross);P=sym(J[:201,:201]+cross.T@shift)
        return P,shift,cm
    def optimize(delta,t,weights,charge_energy=True):
        P,shift,cm=project(G+delta*(1+t)*H2)
        e0,e1,e2=(ef,kf,df) if charge_energy else (0.,0.,0.)
        ds=np.zeros(4) if weights is None else (1+1/delta)*aa**2/(mf*np.array(weights))
        pen=np.repeat(ds[1:],[48,16,16])+e1/eta+e2
        H=sym(P[121:,121:]/mf-D+np.diag(pen));C=P[121:,:121]/mf-K
        he=sym(scale[:,None]*H*scale[None,:]);ev=np.linalg.eigvalsh(he)
        if ev[0]<=0:return {'status':'HESSIAN_NOT_POSITIVE','delta':delta,'hessian_min':float(ev[0])},None
        X=-scale[:,None]*np.linalg.solve(he,scale[:,None]*C)
        station=float(np.linalg.norm(H@X+C,2)/max(np.linalg.norm(C,2),1e-300));assert station<1e-7
        Z=np.vstack([I,X])
        E=A-(e0+e1*eta+ds[0])*I+K.T@X+X.T@K+X.T@D@X-X.T@np.diag(pen)@X
        L=sym(E-Z.T@P@Z/mf)
        L2=sym(A-(e0+e1*eta+ds[0])*I-P[:121,:121]/mf-C.T@X)
        diff=float(np.linalg.norm(L-L2,2));assert diff<1e-7
        vals,Q=np.linalg.eigh(L)
        rec={'status':'PASS_SAMPLED_OPTIMUM','delta':delta,'t':t,'weights':weights,'charged_energy':charge_energy,
            'energy_young_eta':eta,'constraint_metric_min':cm,'hessian_min':float(ev[0]),'stationarity_relative':station,
            'square_completion_difference':diff,'proxy4':float(vals[-4]),'proxy5':float(vals[-5]),'proxy8':float(vals[-8]),
            'positive_count':int(sum(vals>0)),'above_1e-4':int(sum(vals>1e-4)),'corrector_norm':float(np.linalg.norm(X,2))}
        return rec,(X,Q[:,::-1],vals[::-1],shift@Z,L)
    def freeze(name,trial):
        X,Q,vals,shift,L=trial;dst=out/name
        np.savez_compressed(dst,X=X,Q=Q,eigenvalues=vals,shift=shift,L=L)
        return sha(dst.read_bytes())
    limit,trial=optimize(0.,0.,None,True);center,ctr=optimize(0.,0.,None,False)
    r.update(status='LIMIT_EVALUATED',zero_transport=limit,unbounded_error_free_center=center);save()
    if trial is None or ctr is None:
        r.update(status='STOP_HESSIAN',disposition='inspect Hessian; no finite sampled optimum asserted');save();sys.exit(0)
    r['limit_proposal_sha256']=freeze('zero-limit-proposal.npz',trial);save()
    reports=[];best=None;bestkey=None
    for delta in (.005,.02,.08,.32,.64,1.28,2.56):
        for t in (.125,.25,1.,4.):
            for weights in ((.55,.35,.05,.05),(.75,.15,.05,.05),(.85,.09,.03,.03),(.65,.25,.05,.05),(.45,.35,.10,.10),(.75,.2,.025,.025)):
                rec,pr=optimize(delta,t,weights)
                reports.append(rec)
                if pr is None:continue
                key=(rec['above_1e-4'],rec['proxy5'],rec['proxy4'])
                if bestkey is None or key>bestkey:bestkey=key;best=(rec,pr)
    assert best is not None
    rec,pr=best
    r.update(status='PASS_SCREEN',selected=rec,reports=reports,proposal_sha256=freeze('joint-even-proposal.npz',pr),
        disposition='freeze exact receiver if charged credible fifth or higher; if only limit positive quantify actual budget reduction; if limit negative target correction capacity rather than tail-only')
    save();print(json.dumps({'selected':rec,'zero_transport':limit,'unbounded_error_free_center':center},indent=2),flush=True)
except Exception as ex:
    r.update(error=repr(ex));save();raise
