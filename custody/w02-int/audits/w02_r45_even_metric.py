"""R4.5: incremental even retained metric, exact signed energy inputs.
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
    md=root/'metric-evidence/custody/w02-int/r41-even-metric'
    ed0=root/'energy-evidence/custody/w02-int/r44-even-energy'
    raw=(md/'result.json').read_bytes();assert blob(raw)=='71aa13da585ab17eeca276ca48e6765ecc0d84d4'
    mr=json.loads(raw);assert mr['status']=='PASS_SCREEN' and mr['action_sha256']==r['action_sha256']
    raw=(md/'sampled-even-metric-bank.npz').read_bytes()
    assert sha(raw)==mr['gram_sha256']=='8b704de958d15e0ef8589707218ff4d0fc1f66341b35e00525da0828744a6b50'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        Gold,H2old=z['G'],z['H2']
        assert int(z['cells'])==nc and np.array_equal(z['rj'],rj) and np.array_equal(z['alpha'],alpha_int)
    assert Gold.shape==H2old.shape==(291,291) and np.array_equal(Gold,Gold.T) and np.array_equal(H2old,H2old.T)
    raw=(ed0/'result.json').read_bytes();assert blob(raw)=='26845f046d7e0c921b094c66becd3e98b462f35c'
    er=json.loads(raw);assert er['status']=='PASS_ATTACHMENT' and er['old_action_sha256']==mr['action_sha256']
    raw=(ed0/'expanded-action.npz').read_bytes()
    assert sha(raw)==er['action_sha256']=='fc4cc9714f65066abb27c3f31d54213fd5812195a90dfab9053bb8480d429dd1'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        Y=z['Y'];assert Y.shape==(8193,185) and int(z['scale'])==10**12 and np.array_equal(z['indices'],ms)
        assert sha(np.ascontiguousarray(Y[:,:169],dtype='<i8').tobytes())==mr['action_sha256']
        assert np.array_equal(z['blocks'],[[0,121],[121,169],[169,185]])
        action_allow=[F(str(a))+sqrtup(F(str(b))) for a,b in zip(z['finite_error'],z['tail_squared'])]
        assert action_allow[:2]==[ah,au]
    raw=(ed0/'expanded-energy.npz').read_bytes()
    assert sha(raw)==er['energy_sha256']=='5a986adef2baafd84a442abbe9218242f77cabcf0a7e74d6401b8506ceb629e6'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        e={k:z[k] for k in ('A','K_old','D_old','K_new','D_cross','D_new','scale','A_error','K_old_error','D_old_error','K_new_error','D_cross_error','D_new_error')}
    A=matrix(e,'A');K=np.vstack([matrix(e,'K_old'),matrix(e,'K_new')])
    Dc=matrix(e,'D_cross');D=np.block([[matrix(e,'D_old'),Dc.T],[Dc,matrix(e,'D_new')]])
    assert A.shape==(121,121) and K.shape==(64,121) and D.shape==(64,64)
    assert np.array_equal(A,A.T) and np.array_equal(D,D.T)
    ea=F(str(e['A_error']));ek=F(str(e['K_old_error']))+F(str(e['K_new_error']))
    ed=F(str(e['D_old_error']))+2*F(str(e['D_cross_error']))+F(str(e['D_new_error']))
    assert min(ea,ek,ed)>=0
    # The original 291 sampled RHS and operators are reconstructed in the
    # same ordering and resolution. Reproduce a frozen Gram column for
    # cross-attachment control, counted separately from new inverse solves.
    ctl,info=cg(op,B[:,120],M=pre,rtol=3e-11,maxiter=400);assert info==0
    control=float(np.max(abs(B.T@ctl*dx-Gold[:,120])))
    control2=float(abs(ctl@ctl*dx-H2old[120,120]))
    assert max(control,control2)<1e-8,(control,control2)
    Vnew=np.empty((nc,16),order='F')
    for lo in (0,8):
        v=np.zeros((nc,8));v[ms]=Y[:,169+lo:169+lo+8].astype(float)/1e12
        Vnew[:,lo:lo+8]=idct(v,type=2,norm='ortho',axis=0)*np.sqrt(nc/4)
    assert np.max(abs(Vnew.T@Vnew*dx-(Y[:,169:].astype(float)/1e12).T@(Y[:,169:].astype(float)/1e12)))<1e-7
    del Y
    Unew=np.empty_like(Vnew);Wnew=np.empty_like(Vnew);res=[]
    for i in range(16):
        u,info=cg(op,Vnew[:,i],M=pre,rtol=3e-11,maxiter=400)
        rr=float(np.linalg.norm(op.matvec(u)-Vnew[:,i])/np.linalg.norm(Vnew[:,i]));assert info==0 and rr<2e-9
        Unew[:,i]=u;res.append(rr)
        w,info=cg(op,u,M=pre,rtol=3e-11,maxiter=400)
        rr=float(np.linalg.norm(op.matvec(w)-u)/np.linalg.norm(u));assert info==0 and rr<2e-9
        Wnew[:,i]=w;res.append(rr)
        print('new even inverse and inverse-square',i+1,'/16',flush=True)
    Gc=B.T@Unew*dx;Gn=Vnew.T@Unew*dx;asym=float(np.linalg.norm(Gn-Gn.T,2));Gn=(Gn+Gn.T)/2
    Hc=B.T@Wnew*dx;Hn=Unew.T@Unew*dx;Hn=(Hn+Hn.T)/2
    hcheck=float(np.linalg.norm(Vnew.T@Wnew*dx-Hn,2))
    assert max(asym,hcheck)<1e-8
    # Original order [old action, constraints, new action] -> [old
    # action, new action, constraints]. Bitwise old Gram preservation.
    perm=np.r_[np.arange(169),np.arange(291,307),np.arange(169,291)]
    G=np.block([[Gold,Gc],[Gc.T,Gn]])[np.ix_(perm,perm)]
    H2=np.block([[H2old,Hc],[Hc.T,Hn]])[np.ix_(perm,perm)]
    oldpos=np.r_[np.arange(169),np.arange(185,307)]
    assert np.array_equal(G[np.ix_(oldpos,oldpos)],Gold) and np.array_equal(H2[np.ix_(oldpos,oldpos)],H2old)
    del B,Vnew,Unew,Wnew
    bank=out/'sampled-expanded-even-metric.npz'
    np.savez_compressed(bank,G=G,H2=H2,A=A,K=K,D=D,action_allowance=np.array(list(map(str,action_allow))),
        Aerror=str(ea),Kerror=str(ek),Derror=str(ed),mu=str(mu),rj=rj,alpha=alpha_int,cells=nc,oldpos=oldpos,residual=np.array(res))
    r.update(status='GRAM_ATTACHED',columns=307,cells=nc,new_solves=32,old_control_solves=1,
        old_G_control=control,old_H2_control=control2,new_gram_asymmetry=asym,inverse_square_self_check=hcheck,
        max_relative_residual=max(res),gram_sha256=sha(bank.read_bytes()),energy_sha256=er['energy_sha256'],
        expanded_action_sha256=er['action_sha256'],action_allowance_decimal=list(map(float,action_allow)))
    save()
    I=np.eye(121);mf=float(mu);a0,a1,a2=map(float,action_allow);ef,kf,df=map(float,(ea,ek,ed))
    scale=1/np.sqrt(np.diag(D));assert np.isfinite(scale).all()
    def project(J):
        C=J[185:,185:];cross=J[185:,:185];cm=float(np.linalg.eigvalsh(C)[0]);assert cm>0
        shift=-np.linalg.solve(C,cross)
        P=J[:185,:185]+cross.T@shift
        return (P+P.T)/2,shift,cm
    reports=[];best=None;bestkey=None
    for delta in (.005,.02,.08,.32,.64):
        for t in (.25,1.,4.):
            P,shift,cm=project(G+delta*(1+t)*H2)
            for weights in ((.55,.35,.10),(.75,.20,.05),(.85,.12,.03),(.65,.25,.10),(.45,.35,.20)):
                w0,w1,w2=weights
                for charge in (True,False):
                    # No-charge diagnostic isolates the sampled ideal, not
                    # a certified bound. Finite energy errors charged in both.
                    d0,d1,d2=[(1+1/delta)*a*a/(mf*w) if charge else 0 for a,w in zip((a0,a1,a2),weights)]
                    eta=.25
                    pen=np.r_[np.full(48,d1),np.full(16,d2)]
                    H=P[121:,121:]/mf-D+np.diag(pen+kf/eta+df)
                    C=P[121:,:121]/mf-K
                    he=scale[:,None]*H*scale[None,:];he=(he+he.T)/2
                    ev,V=np.linalg.eigh(he);top=max(1,float(abs(ev).max()))
                    ridge=max(1e-9*top,-float(ev[0])+1e-9*top)
                    X=-scale[:,None]*(V@((V.T@(scale[:,None]*C))/(ev[:,None]+ridge)))
                    Z=np.vstack([I,X]);E=A-(ef+kf*eta+d0)*I+K.T@X+X.T@K+X.T@D@X-X.T@np.diag(pen+kf/eta+df)@X
                    L=E-Z.T@P@Z/mf;L=(L+L.T)/2
                    vals,Q=np.linalg.eigh(L)
                    rec={'charged':charge,'delta':delta,'t':t,'weights':weights,'energy_young_eta':eta,'constraint_metric_min':cm,
                        'proxy4':float(vals[-4]),'proxy5':float(vals[-5]),'proxy8':float(vals[-8]),'positive_count':int(sum(vals>0)),
                        'above_1e-4':int(sum(vals>1e-4)),'corrector_norm':float(np.linalg.norm(X,2))}
                    reports.append(rec)
                    key=(rec['above_1e-4'],rec['proxy5'],rec['proxy4'])
                    if charge and (bestkey is None or key>bestkey):
                        bestkey=key;best=(rec,X,Q[:,::-1],vals[::-1],shift@Z)
    rec,X,Q,vals,shift=best
    dst=out/'joint-even-proposal.npz';np.savez_compressed(dst,X=X,Q=Q,eigenvalues=vals,shift=shift)
    ideal=max((v for v in reports if not v['charged']),key=lambda v:(v['above_1e-4'],v['proxy5']))
    r.update(status='PASS_SCREEN',selected=rec,ideal_diagnostic=ideal,reports=reports,proposal_sha256=sha(dst.read_bytes()),
        disposition='sampled candidate only; freeze receiver if credible fifth direction; otherwise compare ideal versus charged gap before selecting next intervention')
    save();print(json.dumps({'selected':rec,'ideal_diagnostic':ideal},indent=2),flush=True)
except Exception as ex:
    r.update(error=repr(ex));save();raise
