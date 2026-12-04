"""R4.19: fifth-priority tail-aware projected-gradient candidates from the 112-corrector optimum.
Only four fresh sampled RHS; selection is heuristic.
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
    md=root/'limit-evidence/custody/w02-int/r418-even-metric'
    raw=(md/'result.json').read_bytes();assert blob(raw)=='dcf6dd07ae6b2bb1a75234bf3dffedf8546311ba'
    mr=json.loads(raw);assert mr['status']=='PASS_SCREEN' and mr['zero_transport']['proxy5']<0 and mr['unbounded_error_free_center']['proxy5']<0
    raw=(md/'zero-limit-proposal.npz').read_bytes()
    assert sha(raw)==mr['limit_proposal_sha256']=='ac84eafa7e5ef93d35d5e20969e1b131297798c9c9593b8e5e16463f9f501a81'
    with np.load(io.BytesIO(raw),allow_pickle=False) as p:
        X,Q,V,eig=(p[k] for k in ('X','Q','shift','eigenvalues'))
    assert X.shape==(112,121) and Q.shape==(121,121) and V.shape==(122,121)
    assert np.max(abs(Q.T@Q-np.eye(121)))<1e-8 and eig[4]<0
    ed0=root/'energy-evidence/custody/w02-int/r417-even-energy'
    raw=(ed0/'result.json').read_bytes();assert blob(raw)=='0b641401a4f0065dba026676a28ece5adaf5cb43'
    er=json.loads(raw);assert er['status']=='PASS_ATTACHMENT' and er['old_action_file_sha256']=='fd8c02a6ff8cc8915030c81c30f5aa9fe9bf146ba9176001157c8b57ee7d5298'
    raw=(ed0/'expanded-action.npz').read_bytes()
    assert sha(raw)==er['action_sha256']=='2df0041deb68bb0515dc92c15cda1cafdd11a4ad57fe39e0fa5438d30e34c05f'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        Y=z['Y'];assert Y.shape==(8193,233) and int(z['scale'])==10**12 and np.array_equal(z['indices'],ms)
        assert sha(np.ascontiguousarray(Y[:,:169],dtype='<i8').tobytes())==r['action_sha256']
    Vnew=np.empty((nc,64),order='F')
    for lo in range(0,64,8):
        vv=np.zeros((nc,8));vv[ms]=Y[:,169+lo:169+lo+8].astype(float)/1e12
        Vnew[:,lo:lo+8]=idct(vv,type=2,norm='ortho',axis=0)*np.sqrt(nc/4)
    B=np.column_stack([B[:,:169],Vnew,B[:,169:]]);assert B.shape==(nc,355)
    del Vnew
    raw=(ed0/'even_merged_corrector.npz').read_bytes()
    assert sha(raw)==er['merged_corrector_sha256']=='1eb0b4aa105ba5766a77af38cde6aa69c2a58bde148fc9387a2b83f0a3330460'
    merged_raw=raw
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        oldc={k:z[k] for k in z.files}
    assert oldc['coefficient'].shape==(253,112)
    q=Q[:,4:8];rhs=B@np.vstack([q,X@q,V@q]);del B
    assert rhs.shape==(nc,4)
    u=np.empty_like(rhs);res=[]
    for i in range(4):
        u[:,i],info=cg(op,rhs[:,i],M=pre,rtol=3e-11,maxiter=400)
        rr=float(np.linalg.norm(op.matvec(u[:,i])-rhs[:,i])/np.linalg.norm(rhs[:,i]))
        assert info==0 and rr<2e-9
        res.append(rr)
    response=out/'sampled-response.npz'
    np.savez_compressed(response,Q=q,rhs=rhs,u=u,residual=np.array(res),indices=ms,cells=nc,
        source_proposal_sha256=mr['limit_proposal_sha256'],action_sha256=er['action_sha256'])
    r.update(status='RESPONSE_ATTACHED',response_sha256=sha(response.read_bytes()),max_relative_residual=max(res),
        new_inverse_solves=4,reused_inverse_responses=0)
    save();print('four new sampled responses checkpointed',flush=True)
    joint=load('BO','cr_int_t1d_bo/even_joint.npz')
    occupied=np.union1d(oldc['indices'],joint['indices'])
    assert len(oldc['indices'])==253 and len(joint['indices'])==141
    # Bound candidate support to m<=4096 to respect the inherited W=4096
    # moment expansion (m*pi/4 < W). The exact constructor checks it again.
    cand=np.arange(2,4097,2);cand=cand[~np.isin(cand,occupied)]
    # Construct *numerical* projected candidate coordinates using the
    # exact R4.7 right-inverse center. Recheck against its authenticated
    # old Pn and C, then independently construct selected modes exactly.
    from scipy.special import digamma
    from scipy.fft import dct
    ev=root/'receiver-evidence/custody/w02-int/r415-even-corrector'
    raw=(ev/'even_corrector.npz').read_bytes();assert sha(raw)=='c7c8668fee2cdf450cd994c8262abd824c09e87db40ef7d152e5134ea76f9235'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        P=matrix(z,'P','coefficient_scale');Z=matrix(z,'Z','Zscale')
        prevnew=z['new'];prevPn=matrix(z,'Pn','coefficient_scale');prevC=matrix(z,'C','coefficient_scale')
        prevU=matrix(z,'coefficient','coefficient_scale')
        ns=z['indices'][:141];assert np.array_equal(ns,joint['indices'])
    assert P.shape==(125,141) and Z.shape==(141,125)
    R=Z@np.linalg.solve(P@Z,np.eye(125));assert np.linalg.norm(P@R-np.eye(125),2)<1e-10
    m=ms;ww=np.pi*m/4;w2=ww**2
    zz=.25+1j*ww/2
    ps=digamma(zz)
    # Complex trigamma via recurrence plus asymptotic Bernoulli terms;
    # only its real part is needed in the diagonal. Numerical only.
    zt=zz+32;qi=1/zt
    tri=qi+qi**2/2+qi**3/6-qi**5/30+qi**7/42-qi**9/30+5*qi**11/66-691*qi**13/2730
    for k0 in range(32):tri+=1/(zz+k0)**2
    tri=tri.real
    wt=np.array([np.log(p)/np.sqrt(a) for a,p in pp])
    st=np.array([np.log(a) for a,p in pp])
    sn=np.sin(ww[:,None]*st);cs=np.cos(ww[:,None]*st)
    dd=ww*(ps.imag/2+sn@wt)
    bd=np.empty(len(m));bd[0]=tri[0]/2;bd[1:]=ps.imag[1:]/(2*ww[1:])+tri[1:]/4
    ad=np.empty(len(m));ad[0]=2*(4-st)@wt
    ad[1:]=((4-st)*cs[1:]-sn[1:]/ww[1:,None])@wt
    diag=bd-ad+np.where(m==0,4,2)*(ps.real-np.log(np.pi))
    den=np.where(m==0,2.,np.sqrt(2.))
    ref=.25/(.25+w2)
    matrix_ex=matrix(ex,'E')
    ak=2*np.arange(1,40)+.5;ex=-2*ak**2*np.exp(-4*ak)
    exL=(1/(w2[:,None]+ak**2))*ex/den[:,None]
    exR=1/(ak[:,None]**2+w2)-ref[None,:]/ak[:,None]**2
    # Correction: the reference denominator is a_k^2 + w_0^2,
    # equal to a_k^2 in the even sector.
    h0=dd+(ak**2*np.exp(-4*ak))@(1/(ak[:,None]**2+w2))
    h1=dd*w2-(ak**4*np.exp(-4*ak))@(1/(ak[:,None]**2+w2))
    def raw_action(n):
        ii=np.asarray(n,dtype=int)//2;assert np.array_equal(m[ii],n)
        dif=w2[:,None]-w2[ii][None,:]
        v=np.divide(2*(dd[:,None]-dd[ii][None,:]),dif,out=np.zeros_like(dif),where=dif!=0)
        v[ii,np.arange(len(ii))]=diag[ii]
        return v/den[:,None]
    a0=raw_action(np.array([0]))[:,0]
    def action(n):
        ii=np.asarray(n,dtype=int)//2
        return raw_action(n)-a0[:,None]*ref[ii]+exL@exR[:,ii]
    def term(k):
        k=np.asarray(k);return np.divide(4*np.sin(np.pi*(k%8)/4),np.pi*k,out=np.ones(k.shape,float),where=k!=0)
    wf=np.sqrt(pd['weights'].astype(float)/int(pd['weight_scale']))
    E=matrix_ex
    def constraint_overlap(n):
        n=np.asarray(n);raw=term(j[:,None]-2*n)+term(j[:,None]+2*n)
        raw[j==0,:]=np.where(n==0,np.sqrt(2.),0.)
        raw*=np.where((n//2)%2==0,1.,-1.)[None,:]
        return raw*wf[:,None]
    f0=constraint_overlap(np.array([0]))[:,0]
    def constraint(n):
        ii=np.asarray(n,dtype=int)//2
        Hn=E.T@(constraint_overlap(n)-f0[:,None]*ref[ii])
        mm=np.vstack([np.ones(len(m)),h0/4096,w2/4096**2,h1/4096**3])
        return np.vstack([Hn,mm[:,ii]-mm[:,0,None]*ref[ii]])
    pn=constraint(prevnew);cc=R@pn
    ccheck=float(np.max(abs(cc-prevC)));pcheck=float(np.max(abs(pn-prevPn)))
    r.update(constraint_control={'prior_constraint_center_difference':pcheck,'prior_projection_center_difference':ccheck});save()
    assert max(ccheck,pcheck)<1e-9,(ccheck,pcheck)
    base_action=action(ns)
    old_action=action(prevnew)-base_action@prevC
    # Last 16 physical action columns are the R4.15 batch. Match every
    # row against the authenticated directed action center before scoring.
    oldY=Y[:,217:233].astype(float)/1e12
    actioncheck=float(np.linalg.norm(old_action-oldY,'fro'))
    r['prior_action_frobenius_difference']=actioncheck;save()
    assert actioncheck<1e-7,actioncheck
    # DCT indices are physical Neumann labels, not packed row numbers.
    # Restrict the full transform to the literal retained even labels.
    fullcoef=dct(u,type=2,norm='ortho',axis=0)*np.sqrt(dx)
    assert fullcoef.shape==(nc,4) and np.array_equal(ms,np.arange(0,16385,2))
    ucoef=fullcoef[ms]
    assert ucoef.shape==(8193,4)
    test=np.array([0,2,286,428,8192,16384])
    ph=np.cos((x[:,None]+2)*np.pi*test[None,:]/4)/np.sqrt(2)
    ph[:,0]=.5
    direct=ph.T@u*dx
    check=float(np.max(abs(direct-fullcoef[test])))
    assert check<1e-9,check
    # Adjoint identity against the complete frozen 112 action columns,
    # independently synthesized by midpoint IDCT.
    adcheck=0.
    for lo in range(121,233,8):
        hi=min(lo+8,233)
        vv=np.zeros((nc,hi-lo));vv[ms]=Y[:,lo:hi].astype(float)/1e12
        samples=idct(vv,type=2,norm='ortho',axis=0)*np.sqrt(nc/4)
        adcheck=max(adcheck,float(np.max(abs(samples.T@u*dx-(Y[:,lo:hi].astype(float)/1e12).T@ucoef))))
    assert adcheck<1e-9,adcheck
    cp=out/'retained-response.npz'
    np.savez_compressed(cp,indices=ms,ucoef=ucoef,test_indices=test,direct_test=direct)
    r.update(status='DCT_RESTRICTION_PASS',retained_response_sha256=sha(cp.read_bytes()),
        dct_direct_quadrature_max=check,dct_adjoint_max=adcheck)
    save();print('retained DCT restriction and adjoint PASS',check,adcheck,flush=True)
    Yf=Y.astype(float)/1e12
    xq=X@q;trialY=Yf@np.vstack([q,xq])
    # At a true sampled stationary X, all old corrector gradients vanish.
    z0=root/'limit-evidence/custody/w02-int/r418-even-metric/sampled-expanded-even-metric.npz'
    raw=z0.read_bytes();assert sha(raw)==mr['gram_sha256']=='34553ad52e9007972cf52583256d84acadac45f79e97c656641ac0f8d8484115'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        K0,D0=z['K'],z['D']
    oldgrad=K0@q+D0@xq-Yf[:,121:].T@ucoef/float(mu)
    station=float(np.max(abs(oldgrad)));r['old_corrector_stationarity_max']=station;save()
    assert station<1e-6,station
    def energy_pair(n):
        ii=np.asarray(n,dtype=int)//2
        return np.sqrt(2.)*trialY[ii]-2*ref[ii,None]*trialY[0]
    eb=energy_pair(ns)
    # Float analogue of the inherited directed structured moment tail.
    # It is a selection diagnostic ONLY; the final exact bq_tail replay
    # remains the sole source of directed tail bounds.
    W=4096.;cut=16384.;xt=.75*cut;order=16
    mm=np.array([(ww/W)**(2*l) for l in range(2,order)])
    hm=mm*dd[None,:]/W
    rat=ak[:,None]**2/(ak[:,None]**2+w2)
    for i,l in enumerate(range(2,order)):
        hm[i]+=(((-1)**l)*np.exp(-4*ak)*(ak/W)**(2*l)/W)@rat
    def tail_rows(n):
        ii=np.asarray(n,dtype=int)//2
        return mm[:,ii]-mm[:,0,None]*ref[ii],hm[:,ii]-hm[:,0,None]*ref[ii]
    mb,hb=tail_rows(ns)
    ls=np.arange(2,order)
    tm=36/xt*(W/xt)**(2*ls);thm=2*W/xt**2*(W/xt)**(2*ls)
    remfactor=74/xt*(W/xt)**(2*order)
    def tail_parts(n,C):
        mn,hn=tail_rows(n)
        mp=mn-mb@C;hp=hn-hb@C
        ii=np.asarray(n,dtype=int)//2
        ac=(np.sqrt(len(ns)+1)+1+np.sqrt(np.sum(ref[ns//2]**2)+ref[ii]**2))*np.sqrt(1+np.sum(C*C,axis=0))
        return mp,hp,ac
    mp,hp,ac=tail_parts(prevnew,prevC)
    # Reconstruct previous batch's Frobenius moment norms and exact
    # constructor's common coefficient l1 factor, not a sum of column norms.
    prevnorm=np.linalg.norm(prevU,'fro')
    prevA=(isqrt(len(ns)+len(prevnew))+1+np.linalg.norm(ref[np.r_[ns,prevnew]//2]))*prevnorm
    prev_est=float(np.sqrt(cut/18)*(tm@np.linalg.norm(mp,axis=1)+thm@np.linalg.norm(hp,axis=1)+remfactor*prevA))
    raw=(ev/'even_U_tail.npz').read_bytes()
    assert sha(raw)=='b0e09af3cf4fb0d50bffcd7fd3d99a1db32fff615f6eca6ab94950761fdef204'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        prev_bound=np.sqrt(float(F(str(z['tail'][list(map(int,z['cutoff'])).index(16384)]))))
    assert prev_bound>0 and abs(prev_est/prev_bound-1)<1e-5,(prev_est,prev_bound)
    # Reference per-column RMS from second batch, rather than letting the
    # high-tail third batch set a permissive normalization. Weight is an
    # explicitly heuristic design choice, with unpenalized scores retained.
    tail_ref=8.525778349909716e-5/4
    grad=np.empty((len(cand),4));score=np.empty_like(grad);rawscore=np.empty_like(grad);curv=np.empty(len(cand));tail_proxy=np.empty(len(cand))
    r.update(tail_proxy_control={'prior_batch_estimate':prev_est,'prior_directed_bound':prev_bound,'relative_difference':abs(prev_est/prev_bound-1),'reference_per_column':tail_ref})
    save()
    inverse_overlap=np.empty_like(grad)
    assert callable(constraint_overlap) and callable(constraint)
    for lo in range(0,len(cand),32):
        hi=min(lo+32,len(cand));n=cand[lo:hi];C=R@constraint(n)
        ac=action(n)-base_action@C
        ge=energy_pair(n)-C.T@eb
        ip=ac.T@ucoef
        g=ge-ip/float(mu)
        # Proxy curvature from ||L v||^2/mu, with a positive floor.
        # This ranks gradient gains, not a certified Hessian or sign bound.
        c=np.maximum(np.sum(ac*ac,axis=0)/float(mu),1e-12)
        grad[lo:hi]=g;inverse_overlap[lo:hi]=ip;curv[lo:hi]=c
        mp,hp,ac0=tail_parts(n,C)
        tp=np.sqrt(cut/18)*(tm@abs(mp)+thm@abs(hp)+remfactor*ac0)
        assert np.isfinite(tp).all() and np.all(tp>=0)
        tail_proxy[lo:hi]=tp
        rawscore[lo:hi]=abs(g)/np.sqrt(c[:,None])
        score[lo:hi]=rawscore[lo:hi]/(1+tp[:,None]/tail_ref)
    assert np.isfinite(score).all() and np.all(score.max(axis=0)>0)
    # Persist the entire scoring table before any ranking or exact construction.
    scorepath=out/'candidate-scores.npz'
    np.savez_compressed(scorepath,cand=cand,overlap=inverse_overlap,gradient=grad,curvature_proxy=curv,score=score,rawscore=rawscore,tail_proxy=tail_proxy,Q=q)
    r.update(status='SCORING_ATTACHED',scoring_sha256=sha(scorepath.read_bytes()),scored_candidates=len(cand))
    save();print('projected gradient scoring PASS',len(cand),flush=True)
    # Select more heavily for rank 5, after testing marginal utility in
    # the actual projected objective rather than unprojected overlap.
    ranking=np.argsort(-score,axis=0,kind='stable');chosen=[];owners=[]
    for k in [0,0,0,1,0,0,0,2,0,0,0,3,0,0,0,1]:
        i=next(int(i) for i in ranking[:,k] if int(i) not in chosen)
        chosen.append(i);owners.append(5+k)
    new=cand[chosen];assert len(new)==len(set(new))==16 and not np.intersect1d(new,occupied).size
    # Compare to the same allocation using the unpenalized ranking.
    rawrank=np.argsort(-rawscore,axis=0,kind='stable');rawchosen=[]
    for k in [0,0,0,1,0,0,0,2,0,0,0,3,0,0,0,1]:
        rawchosen.append(next(int(i) for i in rawrank[:,k] if int(i) not in rawchosen))
    r.update(tail_selection={'selected_modes':new.tolist(),'raw_alternative_modes':cand[rawchosen].tolist(),
        'selected_individual_tail_proxy':tail_proxy[chosen].tolist(),
        'raw_alternative_individual_tail_proxy':tail_proxy[rawchosen].tolist(),
        'selected_tail_proxy_rss':float(np.linalg.norm(tail_proxy[chosen])),
        'raw_alternative_tail_proxy_rss':float(np.linalg.norm(tail_proxy[rawchosen])),
        'selected_raw_score':rawscore[chosen].tolist()})
    r.update(gradient_controls={'prior_constraint_center_difference':pcheck,'prior_projection_center_difference':ccheck,
        'prior_action_frobenius_difference':actioncheck,'old_corrector_stationarity_max':station},
        selected_gradient=grad[chosen].tolist(),selected_curvature_proxy=curv[chosen].tolist())
    save()
    np.save(out/'even_new.npy',new)
    np.savez_compressed(out/'selection.npz',cand=cand,overlap=inverse_overlap,score=score,gradient=grad,curvature_proxy=curv,rawscore=rawscore,tail_proxy=tail_proxy,new=new,owners=np.array(owners),Q=q)
    r.update(status='PASS_SELECTION',allocation='12 fifth, 2 sixth, 1 seventh, 1 eighth; heuristic',new=new.tolist(),owners=owners,occupied=len(occupied),candidate_count=len(cand),
        max_relative_residual=max(res),selected_scores=score[chosen].tolist(),selection_sha256=sha((out/'selection.npz').read_bytes()),
        new_sha256=sha((out/'even_new.npy').read_bytes()),source_proposal_sha256=mr['limit_proposal_sha256'])
    save();print('PASS_SELECTION',new.tolist(),flush=True)
    # Prepare minimal original directory layout from exact authenticated
    # members, rather than restoring all 56 archives.
    work=root/'r419-work';work.mkdir(exist_ok=True)
    for st,member in [
      ('BK','even/physical_dictionary.npz'),('BK','even/exceptional.npz'),
      ('BK','even/pole.npz'),('BK','even/physical_gram.npz'),
      ('BO','cr_int_t1d_bo/even_joint.npz'),('BO','cr_int_t1d_bo/even_overlap.npz'),
      ('BO','cr_int_t1d_bo/even_normalization.npz'),
      ('CA','cr_int_t1d_ca/bn_energy.py'),('CA','cr_int_t1d_ca/bq_corrector.py'),
      ('CA','cr_int_t1d_ca/bq_tail.py')]:
        raw=zs[st].read(member);assert sha(raw)==inventory[(st,member)]['sha256']
        dst=work/('cr_int_t1d_bk/'+member if st=='BK' else member)
        dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(raw)
    ca0=work/'cr_int_t1d_ca';np.save(ca0/'even_new.npy',new)
    (ca0/'even_merged_corrector.npz').write_bytes(merged_raw)
    # Source preflight and exact construction separate from heuristic.
    import ast,subprocess,shutil
    for name in ('bn_energy.py','bq_corrector.py','bq_tail.py'):
        ast.parse((ca0/name).read_text())
        shutil.copyfile(ca0/name,out/name)
    subprocess.run([sys.executable,str(ca0/'bq_corrector.py'),'0'],check=True)
    shutil.copyfile(ca0/'even_corrector.npz',out/'even_corrector.npz')
    r['corrector_sha256']=sha((out/'even_corrector.npz').read_bytes());r['status']='CORRECTOR_ATTACHED';save()
    subprocess.run([sys.executable,str(ca0/'bq_tail.py'),'0'],check=True)
    shutil.copyfile(ca0/'even_U_tail.npz',out/'even_U_tail.npz')
    r['tail_sha256']=sha((out/'even_U_tail.npz').read_bytes());r['status']='TAIL_ATTACHED';save()
    subprocess.run([sys.executable,str(root/'custody/w02-int/audits/w02_r42_even_audit.py'),
      str(ca0/'even_corrector.npz'),str(work/'cr_int_t1d_bo/even_joint.npz'),str(ca0/'even_merged_corrector.npz'),
      str(out/'receiver-audit.json')],check=True)
    with np.load(out/'even_U_tail.npz',allow_pickle=False) as z:
        cuts=list(map(int,z['cutoff']));assert cuts.count(16384)==1 and cuts.count(65536)==1
        tails={str(k):float(F(str(z['tail'][i]))) for i,k in enumerate(cuts)}
        assert all(v>=0 for v in tails.values())
    r.update(status='PASS_CORRECTOR',receiver_audit_sha256=sha((out/'receiver-audit.json').read_bytes()),
        tail_diagnostics=tails,disposition='exact constraint/moment-null corrector and tail construction under inherited source assumptions; action and signed energy still pending')
    save();print('PASS_CORRECTOR 16 new even modes',flush=True)
except Exception as e:
    import traceback
    r.update(last_completed_status=r['status'],status='FAILED',error=repr(e),traceback=traceback.format_exc());save();raise
