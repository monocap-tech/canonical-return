"""R4.22: fifth-batch incremental metric with 128 correctors and seven action budgets.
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
    md=root/'metric-evidence/custody/w02-int/r418-even-metric'
    ed0=root/'energy-evidence/custody/w02-int/r421-even-energy'
    raw=(md/'result.json').read_bytes();assert blob(raw)=='dcf6dd07ae6b2bb1a75234bf3dffedf8546311ba'
    mr=json.loads(raw);assert mr['status']=='PASS_SCREEN' and mr['columns']==355
    raw=(md/'sampled-expanded-even-metric.npz').read_bytes()
    assert sha(raw)==mr['gram_sha256']=='34553ad52e9007972cf52583256d84acadac45f79e97c656641ac0f8d8484115'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        Gold,H2old=z['G'],z['H2'];aaold=list(map(F,map(str,z['action_allowance'])))
        assert int(z['cells'])==nc and np.array_equal(z['rj'],rj) and np.array_equal(z['alpha'],alpha_int)
        Aold,Kold,Dold=z['A'],z['K'],z['D']
    assert Gold.shape==H2old.shape==(355,355) and np.array_equal(Gold,Gold.T) and np.array_equal(H2old,H2old.T)
    raw=(ed0/'result.json').read_bytes();assert blob(raw)=='bec0d288e120d425535ef40bb8cdf82c069e8410'
    er=json.loads(raw);assert er['status']=='PASS_ATTACHMENT' and er['old_energy_blocks']=='LITERAL_PRESERVED'
    assert er['old_action_file_sha256']==mr['expanded_action_sha256']
    raw=(ed0/'expanded-action.npz').read_bytes()
    assert sha(raw)==er['action_sha256']=='b95027198c8a57d81c059c924a9477d83621d7bf435de1c8098909112d7efbc4'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        Y=z['Y'];assert Y.shape==(8193,249) and int(z['scale'])==10**12 and np.array_equal(z['indices'],ms)
        assert sha(np.ascontiguousarray(Y[:,:169],dtype='<i8').tobytes())==r['action_sha256']
        assert sha(np.ascontiguousarray(Y[:,:233],dtype='<i8').tobytes())==er['old_action_sha256']
        assert np.array_equal(z['blocks'],[[0,121],[121,169],[169,185],[185,201],[201,217],[217,233],[233,249]])
        action_allow=[F(str(a))+sqrtup(F(str(b))) for a,b in zip(z['finite_error'],z['tail_squared'])]
        assert action_allow[:6]==aaold and action_allow[:2]==[ah,au]
    raw=(ed0/'expanded-energy.npz').read_bytes()
    assert sha(raw)==er['energy_sha256']=='c48964f28e7f27bc96513626c42efafe380f541914d83555e9dfe59d002f6a22'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        e={k:z[k] for k in ('A','K','D','scale','A_error','K_error','D_error')}
    A,K,D=[matrix(e,k) for k in ('A','K','D')]
    assert A.shape==(121,121) and K.shape==(128,121) and D.shape==(128,128)
    assert np.array_equal(A,Aold) and np.array_equal(K[:112],Kold) and np.array_equal(D[:112,:112],Dold)
    assert np.array_equal(A,A.T) and np.array_equal(D,D.T)
    ea,ek,ed=[F(str(e[k])) for k in ('A_error','K_error','D_error')]
    assert min(ea,ek,ed)>=0
    # Reconstruct all earlier batches in the original 355 ordering.
    extra=np.empty((nc,80),order='F')
    for lo in range(0,80,8):
        v=np.zeros((nc,8));v[ms]=Y[:,169+lo:169+lo+8].astype(float)/1e12
        extra[:,lo:lo+8]=idct(v,type=2,norm='ortho',axis=0)*np.sqrt(nc/4)
    yy=Y[:,169:].astype(float)/1e12
    assert np.max(abs(extra.T@extra*dx-yy.T@yy))<1e-7
    B=np.column_stack([B[:,:169],extra[:,:64],B[:,169:]])
    Vnew=extra[:,64:].copy();del extra,Y,yy
    assert B.shape==(nc,355)
    ctl,info=cg(op,B[:,232],M=pre,rtol=3e-11,maxiter=400);assert info==0
    control=float(np.max(abs(B.T@ctl*dx-Gold[:,232])))
    control2=float(abs(ctl@ctl*dx-H2old[232,232]));assert max(control,control2)<1e-8
    Unew=np.empty_like(Vnew);Wnew=np.empty_like(Vnew);res=[]
    for i in range(16):
        u,info=cg(op,Vnew[:,i],M=pre,rtol=3e-11,maxiter=400)
        rr=float(np.linalg.norm(op.matvec(u)-Vnew[:,i])/np.linalg.norm(Vnew[:,i]));assert info==0 and rr<2e-9
        Unew[:,i]=u;res.append(rr)
        w,info=cg(op,u,M=pre,rtol=3e-11,maxiter=400)
        rr=float(np.linalg.norm(op.matvec(w)-u)/np.linalg.norm(u));assert info==0 and rr<2e-9
        Wnew[:,i]=w;res.append(rr)
        print('fifth batch inverse and inverse-square',i+1,'/16',flush=True)
    Gc=B.T@Unew*dx;Gn=Vnew.T@Unew*dx;asym=float(np.linalg.norm(Gn-Gn.T,2));Gn=(Gn+Gn.T)/2
    Hc=B.T@Wnew*dx;Hn=Unew.T@Unew*dx;Hn=(Hn+Hn.T)/2
    hcheck=float(np.linalg.norm(Vnew.T@Wnew*dx-Hn,2));assert max(asym,hcheck)<1e-8
    perm=np.r_[np.arange(233),np.arange(355,371),np.arange(233,355)]
    G=np.block([[Gold,Gc],[Gc.T,Gn]])[np.ix_(perm,perm)]
    H2=np.block([[H2old,Hc],[Hc.T,Hn]])[np.ix_(perm,perm)]
    oldpos=np.r_[np.arange(233),np.arange(249,371)]
    assert np.array_equal(G[np.ix_(oldpos,oldpos)],Gold) and np.array_equal(H2[np.ix_(oldpos,oldpos)],H2old)
    del B,Vnew,Unew,Wnew
    bank=out/'sampled-expanded-even-metric.npz'
    np.savez_compressed(bank,G=G,H2=H2,A=A,K=K,D=D,action_allowance=np.array(list(map(str,action_allow))),
        Aerror=str(ea),Kerror=str(ek),Derror=str(ed),mu=str(mu),rj=rj,alpha=alpha_int,cells=nc,oldpos=oldpos,residual=np.array(res))
    r.update(status='GRAM_ATTACHED',columns=371,cells=nc,new_solves=32,old_control_solves=1,
        old_G_control=control,old_H2_control=control2,new_gram_asymmetry=asym,inverse_square_self_check=hcheck,
        max_relative_residual=max(res),gram_sha256=sha(bank.read_bytes()),energy_sha256=er['energy_sha256'],
        expanded_action_sha256=er['action_sha256'],action_allowance_decimal=list(map(float,action_allow)))
    save()
    I=np.eye(121);mf=float(mu);aa=np.array(list(map(float,action_allow)));ef,kf,df=map(float,(ea,ek,ed));eta=.25
    scale=1/np.sqrt(np.diag(D));assert np.isfinite(scale).all()
    def sym(a):return (a+a.T)/2
    def project(J):
        C=J[249:,249:];cross=J[249:,:249];cm=float(np.linalg.eigvalsh(C)[0]);assert cm>0
        shift=-np.linalg.solve(C,cross);P=sym(J[:249,:249]+cross.T@shift)
        return P,shift,cm
    def optimize(delta,t,weights,charge_energy=True):
        P,shift,cm=project(G+delta*(1+t)*H2)
        e0,e1,e2=(ef,kf,df) if charge_energy else (0.,0.,0.)
        ds=np.zeros(7) if weights is None else (1+1/delta)*aa**2/(mf*np.array(weights))
        pen=np.repeat(ds[1:],[48,16,16,16,16,16])+e1/eta+e2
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
    # Capacity nesting control: embed the previous zero-limit trial in the
    # expanded space, with new correctors exactly zero, and retain its shift.
    raw=(md/'zero-limit-proposal.npz').read_bytes()
    assert sha(raw)==mr['limit_proposal_sha256']=='ac84eafa7e5ef93d35d5e20969e1b131297798c9c9593b8e5e16463f9f501a81'
    with np.load(io.BytesIO(raw),allow_pickle=False) as p:
        xo=p['X'];vo=p['shift'];lo=p['L']
    assert xo.shape==(112,121) and vo.shape==(122,121) and lo.shape==(121,121)
    zo=np.vstack([I,xo,np.zeros((16,121)),vo])
    fixed=sym(A-(ef+kf*eta)*I+K[:112].T@xo+xo.T@K[:112]+xo.T@D[:112,:112]@xo-(kf/eta+df)*xo.T@xo-zo.T@G@zo/mf)
    nest=float(np.linalg.norm(fixed-lo,2));assert nest<1e-7,nest
    xl,ql,vl,sl,ll=trial
    gain=sym(ll-fixed);gain_min=float(np.linalg.eigvalsh(gain)[0]);assert gain_min>-1e-7,gain_min
    r.update(old_limit_embedding_difference=nest,capacity_gain_min=gain_min,
        capacity_gain_fifth=float(limit['proxy5']-mr['zero_transport']['proxy5']))
    # Budget separation on fixed optimal fifth direction, not a certificate.
    z5=np.r_[ql[:,4],xl@ql[:,4],sl@ql[:,4]]
    blocks=[z5[:121],z5[121:169],z5[169:185],z5[185:201],z5[201:217],z5[217:233],z5[233:249]]
    b=float(sum(a*np.linalg.norm(v) for a,v in zip(aa,blocks))**2/mf)
    a=float(z5@H2@z5/mf);assert a>=0 and b>=0
    parts=np.array([ai*np.linalg.norm(v) for ai,v in zip(aa,blocks)])
    assert abs(b-float(parts.sum()**2/mf))<1e-12
    r['fixed_fifth_budget']={'action_budget':b,'inverse_square_cost':a,'optimistic_transport_loss':b+2*np.sqrt(a*b),
        'optimistic_current_value':float(limit['proxy5']-b-2*np.sqrt(a*b)),
        'block_weighted_norms':parts.tolist(),'block_fraction':(parts/parts.sum()).tolist()}
    sensitivity=[]
    for k in range(7):
        for factor in (0.,.1,.5):
            pp=parts.copy();pp[k]*=factor;bb=float(pp.sum()**2/mf)
            sensitivity.append({'block':k,'allowance_factor':factor,'optimistic_fixed_fifth':float(limit['proxy5']-bb-2*np.sqrt(a*bb))})
    r['counterfactual_fixed_fifth_sensitivity']=sensitivity
    save()
    reports=[];best=None;bestkey=None
    for delta in (.005,.02,.08,.32,.64,1.28,2.56,5.12):
        for t in (.125,.25,1.,4.):
            for prior in ((.48,.24,.04,.04,.16,.04),(.68,.15,.025,.025,.08,.04),(.78,.09,.02,.02,.06,.03),(.58,.20,.03,.03,.12,.04),(.40,.25,.05,.05,.20,.05),(.68,.17,.02,.02,.08,.03),(.53,.18,.025,.025,.20,.04),(.63,.14,.025,.025,.15,.03)):
                weights=tuple(.97*w for w in prior)+(.03,)
                assert abs(sum(weights)-1)<1e-12 and len(weights)==7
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
    import traceback
    r.update(last_completed_status=r['status'],status='FAILED',error=repr(ex),traceback=traceback.format_exc());save();raise
