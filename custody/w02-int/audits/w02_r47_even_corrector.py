"""R4.7: targeted even complement modes from the frozen R4.6 zero-transport trial.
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
    md=root/'limit-evidence/custody/w02-int/r46-even-limit'
    raw=(md/'result.json').read_bytes();assert blob(raw)=='ca0442d48c0c313f7d280a54480a914165597a22'
    mr=json.loads(raw);assert mr['status']=='PASS_LIMIT_SCREEN' and mr['zero_transport']['proxy5']<0 and mr['unbounded_error_free_center']['proxy5']<0
    raw=(md/'zero-limit-proposal.npz').read_bytes()
    assert sha(raw)==mr['limit_proposal_sha256']=='018018d4ad60769977ecaf0a985e6ce51872cba06a1ac015047cca6e7dcc850f'
    with np.load(io.BytesIO(raw),allow_pickle=False) as p:
        X,Q,V,eig=(p[k] for k in ('X','Q','shift','eigenvalues'))
    assert X.shape==(64,121) and Q.shape==(121,121) and V.shape==(122,121)
    assert np.max(abs(Q.T@Q-np.eye(121)))<1e-8 and eig[4]<0
    ed0=root/'energy-evidence/custody/w02-int/r44-even-energy'
    raw=(ed0/'result.json').read_bytes();assert blob(raw)=='26845f046d7e0c921b094c66becd3e98b462f35c'
    er=json.loads(raw);assert er['status']=='PASS_ATTACHMENT' and er['old_action_sha256']==r['action_sha256']
    raw=(ed0/'expanded-action.npz').read_bytes()
    assert sha(raw)==er['action_sha256']=='fc4cc9714f65066abb27c3f31d54213fd5812195a90dfab9053bb8480d429dd1'
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        Y=z['Y'];assert Y.shape==(8193,185) and int(z['scale'])==10**12 and np.array_equal(z['indices'],ms)
        assert sha(np.ascontiguousarray(Y[:,:169],dtype='<i8').tobytes())==er['old_action_sha256']
    Vnew=np.empty((nc,16),order='F')
    for lo in (0,8):
        vv=np.zeros((nc,8));vv[ms]=Y[:,169+lo:169+lo+8].astype(float)/1e12
        Vnew[:,lo:lo+8]=idct(vv,type=2,norm='ortho',axis=0)*np.sqrt(nc/4)
    B=np.column_stack([B[:,:169],Vnew,B[:,169:]]);assert B.shape==(nc,307)
    del Y,Vnew
    raw=(ed0/'even_merged_corrector.npz').read_bytes()
    assert sha(raw)==er['merged_corrector_sha256']=='c25ec13da1d41ebcf6fa1b545d34d4959eb8c864a4bfbd2a2e40421d97d983be'
    merged_raw=raw
    with np.load(io.BytesIO(raw),allow_pickle=False) as z:
        oldc={k:z[k] for k in z.files}
    assert oldc['coefficient'].shape==(205,64)
    q=Q[:,4:8];rhs=B@np.vstack([q,X@q,V@q]);del B
    u=np.empty_like(rhs);res=[]
    for i in range(4):
        u[:,i],info=cg(op,rhs[:,i],M=pre,rtol=3e-11,maxiter=400)
        rr=float(np.linalg.norm(op.matvec(u[:,i])-rhs[:,i])/np.linalg.norm(rhs[:,i]))
        assert info==0 and rr<2e-9
        res.append(rr)
    joint=load('BO','cr_int_t1d_bo/even_joint.npz')
    occupied=np.union1d(oldc['indices'],joint['indices'])
    assert len(oldc['indices'])==205 and len(joint['indices'])==141
    # Bound candidate support to m<=4096 to respect the inherited W=4096
    # moment expansion (m*pi/4 < W). The exact constructor checks it again.
    cand=np.arange(2,4097,2);cand=cand[~np.isin(cand,occupied)]
    full=np.zeros((N,4));full[mask]=u
    ff=fft(full,axis=0);x0=-4+4/N
    overlap=(ff[cand]*np.exp(-1j*np.pi*cand*x0/4)[:,None]).real*dx/np.sqrt(2)
    for i in (0,len(cand)//2,len(cand)-1):
        direct=np.cos(np.pi*cand[i]*x/4)@u*dx/np.sqrt(2)
        assert np.max(abs(overlap[i]-direct))<1e-9
    score=np.abs(overlap)*np.sqrt(np.log(2+cand))[:,None]
    assert np.all(np.isfinite(score)) and np.all(score.max(axis=0)>0)
    ranking=np.argsort(-score,axis=0,kind='stable')
    # Allocate sixteen choices: eight at rank5, four at rank6,
    # two each at ranks7/8. Avoid duplicates, retain all actual scores.
    chosen=[];owners=[]
    for k in [0,1,2,3,0,1,0,0]*2:
        i=next(int(i) for i in ranking[:,k] if int(i) not in chosen)
        chosen.append(i);owners.append(5+k)
    new=cand[chosen];assert len(new)==len(set(new))==16 and not np.intersect1d(new,occupied).size
    np.save(out/'even_new.npy',new)
    np.savez_compressed(out/'selection.npz',cand=cand,overlap=overlap,score=score,new=new,owners=np.array(owners),Q=q)
    r.update(status='PASS_SELECTION',new=new.tolist(),owners=owners,occupied=len(occupied),candidate_count=len(cand),
        max_relative_residual=max(res),selected_scores=score[chosen].tolist(),selection_sha256=sha((out/'selection.npz').read_bytes()),
        new_sha256=sha((out/'even_new.npy').read_bytes()),source_proposal_sha256=mr['limit_proposal_sha256'])
    save();print('PASS_SELECTION',new.tolist(),flush=True)
    # Prepare minimal original directory layout from exact authenticated
    # members, rather than restoring all 56 archives.
    work=root/'r47-work';work.mkdir(exist_ok=True)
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
    r.update(status='FAILED',error=repr(e));save();raise
