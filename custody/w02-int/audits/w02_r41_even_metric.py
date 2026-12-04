"""R4.1: parity-specific retained physical metric, reuse exact historical even bank.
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
    U=np.empty_like(B);res=[]
    for i in range(291):
        u,info=cg(op,B[:,i],M=pre,rtol=3e-11,maxiter=400)
        rr=float(np.linalg.norm(op.matvec(u)-B[:,i])/np.linalg.norm(B[:,i]))
        assert info==0 and rr<2e-9,(i,info,rr)
        U[:,i]=u;res.append(rr)
        if (i+1)%32==0 or i==290:
            r.update(status='SOLVING',completed=i+1,max_residual=max(res));save()
            print('sampled even inverse',i+1,'/291',flush=True)
    G=B.T@U*dx;asym=float(np.linalg.norm(G-G.T,2));G=(G+G.T)/2
    H2=U.T@U*dx;H2=(H2+H2.T)/2
    assert asym<1e-4 and np.isfinite(G).all() and np.isfinite(H2).all()
    drift=float(np.linalg.norm(G-(G0+G0.T)/2,2))
    del B,U
    # Persist the complete metric bank before optimization. The historical
    # Gram comparison is diagnostic: no presupposed agreement tolerance.
    bank=out/'sampled-even-metric-bank.npz'
    np.savez_compressed(bank,G=G,H2=H2,legacy_G=G0,K=K,D=D,
        head_allowance=str(ah),corrector_allowance=str(au),eps=str(eps),Kerror=str(ek),Derror=str(ed),mu=str(mu),
        rj=rj,alpha=alpha_int,cells=nc,residual=np.array(res))
    r.update(status='GRAM_ATTACHED',columns=291,cells=nc,constraint_gram_min=cmin,gram_asymmetry=asym,
        legacy_gram_operator_difference=drift,max_relative_residual=max(res),gram_sha256=sha(bank.read_bytes()))
    save()
    I=np.eye(121);mf=float(mu);hf,uf,ef,kf,df=map(float,(ah,au,eps,ek,ed))
    scale=1/np.sqrt(np.diag(D));assert np.isfinite(scale).all()
    def project(J):
        C=J[169:,169:];cross=J[169:,:169];cm=float(np.linalg.eigvalsh(C)[0]);assert cm>0
        shift=-np.linalg.solve(C,cross)
        P=J[:169,:169]+cross.T@shift
        return (P+P.T)/2,shift,cm
    def comparison(P,X,delta,t,w,eta,shift,name):
        Z=np.vstack([I,X]);XtX=X.T@X
        penalty=(1+1/delta)/mf*(hf*hf/w*I+uf*uf/(1-w)*XtX)
        E=(1-ef-kf*eta)*I+K.T@X+X.T@K+X.T@D@X-(kf/eta+df)*XtX
        L=E-Z.T@P@Z/mf-penalty;L=(L+L.T)/2
        vals,Q=np.linalg.eigh(L)
        return {'name':name,'delta':delta,'t':t,'head_weight':w,'energy_young_eta':eta,
            'proxy4':float(vals[-4]),'proxy5':float(vals[-5]),'proxy8':float(vals[-8]),'positive_count':int(sum(vals>0)),
            'above_1e-4':int(sum(vals>1e-4)),'corrector_norm':float(np.linalg.norm(X,2))},(X,Q[:,::-1],vals[::-1],shift@Z)
    reports=[];candidates=[]
    for delta in (.005,.02,.08,.32):
        for t in (.25,1.,4.):
            P,shift,cm=project(G+delta*(1+t)*H2)
            for w in (.35,.55,.75):
                for eta in (.25,1.,4.):
                    H=P[121:,121:]/mf-D+np.eye(48)*(kf/eta+df+(1+1/delta)*uf*uf/(mf*(1-w)))
                    C=P[121:,:121]/mf-K
                    he=scale[:,None]*H*scale[None,:];he=(he+he.T)/2
                    ev,V=np.linalg.eigh(he);top=max(1,float(abs(ev).max()))
                    ridge=max(1e-9*top,-float(ev[0])+1e-9*top)
                    X=-scale[:,None]*(V@((V.T@(scale[:,None]*C))/(ev[:,None]+ridge)))
                    rec,pr=comparison(P,X,delta,t,w,eta,shift,'joint');rec['constraint_metric_min']=cm
                    reports.append(rec);candidates.append(pr)
    idx=max(range(len(reports)),key=lambda i:(reports[i]['above_1e-4'],reports[i]['proxy5'],reports[i]['proxy4']))
    X,Q,vals,shift=candidates[idx];n=reports[idx]['positive_count']
    dst=out/'joint-even-proposal.npz';np.savez_compressed(dst,X=X,Q=Q,eigenvalues=vals,shift=shift)
    r.update(status='PASS_SCREEN',selected=reports[idx],reports=reports,proposal_sha256=sha(dst.read_bytes()),
        disposition='sampled comparison only; if five credible directions freeze exact receiver; otherwise target new even complement correctors before another large solve')
    save();print(json.dumps(r['selected'],indent=2),flush=True)
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
