"""R4.23: exact rational five-column even receiver; finer sampled inverse proposal only."""
import hashlib,io,json,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
from scipy.fft import idct,fft,ifft
from scipy.sparse.linalg import LinearOperator,cg
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p,h,git=False):
    b=p.read_bytes();assert (blob(b) if git else sha(b))==h,p;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def obj(a):return np.vectorize(int,otypes=[object])(a)
def strs(a):return np.array(a,dtype=str)
def fm(a,s):return np.vectorize(lambda x:F(int(x),int(s)),otypes=[object])(a)
def dyadic(a):
    assert np.isfinite(a).all()
    b=[float(x).as_integer_ratio() for x in a.flat];s=max(y for x,y in b)
    return np.array([x*(s//y) for x,y in b],object).reshape(a.shape),s
def sqrtup(x,g=10**40):
    assert x>=0
    q=isqrt(x.numerator*g*g//x.denominator)
    return F(q+(F(q*q,g*g)<x),g)
def rows(a):return max(sum(abs(x) for x in row) for row in a)
def opnorm(a,s):return sqrtup(F(rows(a.T@a),s*s))
def sym(a):return (a+a.T)/2
r={'status':'INCOMPLETE','scope':'exact rational receiver and sampled inverse proposal; no continuous sign or rank admission','conditional_index':203}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
save()
try:
    md=root/'metric-evidence/custody/w02-int/r422-even-metric'
    mr=json.loads(read(md/'result.json','cba2bb6c51953c6066d85e68d8be68b7ffc2980a',True))
    assert mr['status']=='PASS_SCREEN' and mr['columns']==371 and mr['selected']['above_1e-4']==5
    assert mr['proposal_sha256']=='4f32569e88badbb332676bac420035b5125626dafa5fd6d0b5ae53b4431f2f72'
    p=npz(read(md/'joint-even-proposal.npz',mr['proposal_sha256']))
    bank=npz(read(md/'sampled-expanded-even-metric.npz',mr['gram_sha256']))
    assert p['Q'].shape==(121,121) and p['X'].shape==(128,121) and p['shift'].shape==(122,121)
    assert p['eigenvalues'][4]>0.001 and p['eigenvalues'][5]<0
    ed=root/'energy-evidence/custody/w02-int/r421-even-energy'
    er=json.loads(read(ed/'result.json','bec0d288e120d425535ef40bb8cdf82c069e8410',True))
    assert er['status']=='PASS_ATTACHMENT' and er['correctors']==128 and er['old_energy_blocks']=='LITERAL_PRESERVED'
    assert er['energy_sha256']==mr['energy_sha256'] and er['action_sha256']==mr['expanded_action_sha256']
    a=npz(read(ed/'expanded-action.npz',er['action_sha256']))
    e=npz(read(ed/'expanded-energy.npz',er['energy_sha256']))
    ms=a['indices'];Y=a['Y'];assert Y.shape==(8193,249) and Y.dtype==np.int64 and int(a['scale'])==10**12
    assert np.array_equal(ms,np.arange(0,16385,2))
    blocks=a['blocks'];assert np.array_equal(blocks,[[0,121],[121,169],[169,185],[185,201],[201,217],[217,233],[233,249]])
    allow=[F(str(v))+sqrtup(F(str(w))) for v,w in zip(a['finite_error'],a['tail_squared'])]
    assert allow==list(map(F,map(str,bank['action_allowance'])))
    inv=root/'inventory-evidence/custody/w02-int/r40-even-inventory'
    ir=json.loads(read(inv/'result.json','7f088790f9ff23bf09030307c25f8d0ab46ea29b',True));assert ir['status']=='PASS_INVENTORY'
    inventory={(v['stage'],v['member']):v for v in json.loads(read(inv/'inventory.json',ir['inventory_sha256']))}
    zs={}
    for st in ('BK','CA','BU'):
        raw=b''.join(p.read_bytes() for p in sorted((root/'custody/T1D-archives/parts'/f'CR-INT-T1D-{st}-reproducibility.zip').glob('part-*.bin')))
        assert len(raw)==ir['archives'][st]['bytes'] and sha(raw)==ir['archives'][st]['sha256']
        zs[st]=zipfile.ZipFile(io.BytesIO(raw))
    def load(st,path):
        b=zs[st].read(path);v=inventory[(st,path)];assert len(b)==v['bytes'] and sha(b)==v['sha256'];return npz(b)
    pd=load('BK','even/physical_dictionary.npz');ex=load('BK','even/exceptional.npz')
    old=load('CA','cr_int_t1d_ca/bx_full_proposal.npz');bu=load('BU','surplus_circle.npz')
    j=pd['indices'];rj=old['rj'];alpha=old['alpha']
    assert len(j)==5081 and len(set(j))==5081 and sum(j==0)==1 and np.all(j%2==0)
    assert len(rj)==1890 and len(set(rj))==1890 and np.all(rj%2==0) and np.all(rj>=0)
    assert not np.intersect1d(j,rj).size and np.all((alpha>0)&(alpha<10**8))
    assert np.array_equal(alpha,bu['alpha']) and np.array_equal(rj,bank['rj']) and np.array_equal(alpha,bank['alpha'])
    n=5;Q=p['Q'][:,:n];q,qs=dyadic(Q);x,xs=dyadic(p['X']@Q);h,hs=dyadic(p['shift']@Q)
    defect=rows(fm(q.T@q,qs*qs)-np.eye(n,dtype=object));assert defect<1
    den=qs*xs;Z=np.vstack([q*xs,x*qs]);assert Z.shape==(249,n)
    S=10**18
    yc=np.vstack([obj(Y[i:i+256])@Z*S//(den*10**12) for i in range(0,len(ms),256)])
    rounding=F(isqrt(yc.size)+1,S);assert yc.shape==(8193,n)
    G=10**50;ee=obj(ex['E']);es=int(ex['scale']);ws=int(pd['weight_scale']);ww=obj(pd['weights'])
    assert ee.shape==(5081,121) and min(ww)>0
    v=ee@h[:121];denh=es*hs;wr=np.array([isqrt(int(z)*G*G//ws) for z in ww],object)
    l=np.minimum(wr[:,None]*v,(wr[:,None]+1)*v)//denh
    u=-((-np.maximum(wr[:,None]*v,(wr[:,None]+1)*v))//denh)
    tc=(l+u)//2;tr=sqrtup(F(sum(int(z)**2 for z in np.maximum(tc-l,u-tc).flat),G*G))
    rep=tr+rounding
    mu=F(str(bank['mu']));assert mu==F(17,10000)
    delta=F(str(mr['selected']['delta']));t=F(str(mr['selected']['t']));assert delta==F(2,25) and t==F(1,8)
    # Retain selected seven weights, reserve 0.1 percent for representation.
    prior=list(map(F,('0.6596','0.1649','0.0194','0.0194','0.0776','0.0291','0.03')))
    assert sum(prior)==1 and max(abs(float(w)-v) for w,v in zip(prior,mr['selected']['weights']))<1e-14
    weights=[F(999,1000)*w for w in prior]+[F(1,1000)];assert sum(weights)==1 and min(weights)>0
    terms=[(f'action-{lo}-{hi}',v,Z[lo:hi],den) for (lo,hi),v in zip(blocks,allow)]
    terms.append(('representation',rep,np.eye(n,dtype=object),1))
    budget=np.zeros((n,n),object)
    for (_,v,m,s),weight in zip(terms,weights):budget+=v*v/weight*fm(m.T@m,s*s)
    penalty=(1+1/delta)*budget/mu
    es=int(e['scale']);A,K,D=[obj(e[k]) for k in ('A','K','D')]
    assert A.shape==(121,121) and K.shape==(128,121) and D.shape==(128,128)
    E=fm(q.T@A@q,qs*qs*es);mix=fm(x.T@K@q,xs*qs*es);E+=mix+mix.T+fm(x.T@D@x,xs*xs*es)
    ea,ek,edr=[F(str(e[k])) for k in ('A_error','K_error','D_error')]
    qn,xn=opnorm(q,qs),opnorm(x,xs);energy_radius=ea*qn**2+2*ek*qn*xn+edr*xn**2
    assert np.array_equal(E,E.T) and np.array_equal(penalty,penalty.T)
    # Freeze exact centers and all rational bounds before sampled solve.
    dest=out/'receiver.npz'
    np.savez_compressed(dest,ms=ms,neumann=strs(yc),neumann_scale=str(S),trig_indices=j,trig_center=strs(tc),trig_scale=str(G),
        pole_coeff=strs(h[121:]),pole_scale=str(hs),E=strs(E),energy_error=str(energy_radius),D=strs(budget),penalty=strs(penalty),
        mu=str(mu),delta=str(delta),t=str(t),surplus_indices=rj,surplus_weights=alpha,parity=0)
    coord=out/'trial-coordinates.npz'
    np.savez_compressed(coord,Q=strs(q),Qscale=str(qs),X=strs(x),Xscale=str(xs),shift=strs(h),shift_scale=str(hs),
        weights=strs(weights),trig_error=str(tr),rounding=str(rounding))
    # Same-grid control with frozen trial in the authenticated metric.
    zf=np.vstack([q.astype(float)/qs,x.astype(float)/xs,h.astype(float)/hs])
    gp=zf.T@bank['G']@zf;hp=zf.T@bank['H2']@zf
    oldcomparison=sym(np.array(E-penalty,float)-(gp+float(delta*(1+t))*hp)/float(mu)-float(energy_radius)*np.eye(n))
    oldeig=np.linalg.eigvalsh(oldcomparison)
    r.update(status='RECEIVER_ATTACHED',columns=n,receiver_sha256=sha(dest.read_bytes()),coordinates_sha256=sha(coord.read_bytes()),
        source_proposal_sha256=mr['proposal_sha256'],Q_gram_defect=str(defect),representation_radius=str(rep),energy_radius=str(energy_radius),
        penalty_row_upper=str(rows(penalty)),same_grid_min=float(oldeig[0]),weights=[{'block':name,'weight':str(w),'allowance':str(v)} for (name,v,_,_),w in zip(terms,weights)])
    save();assert oldeig[0]>0,'frozen same-grid comparison lost positivity'
    # Independent finer sampled even inverse; not a continuous certificate.
    nc=131072;N=2*nc;dx=4/nc;xv=-2+(np.arange(nc)+.5)*dx
    vv=np.zeros((nc,n));vv[ms]=yc.astype(float)/S;V=idct(vv,type=2,norm='ortho',axis=0)*np.sqrt(nc/4)
    phase0=np.exp(1j*(-np.pi/2+np.pi/(4*nc))*j);factor=np.where(j==0,1/np.sqrt(8),.5)
    z=np.zeros((4*nc,n),complex);np.add.at(z,j%(4*nc),tc.astype(float)/G*(phase0*factor)[:,None])
    V+=(ifft(z,axis=0)*4*nc).real[nc//2:nc//2+nc]
    V+=np.cosh(xv/2)[:,None]*(h[121:].astype(float)/hs)
    for i in (0,17,nc//2,nc-1):
        ph=np.cos(ms*np.pi*(xv[i]+2)/4)/np.sqrt(2);ph[0]=.5
        direct=ph@(yc.astype(float)/S)+(np.cos(j*np.pi*xv[i]/8)*factor)@(tc.astype(float)/G)+np.cosh(xv[i]/2)*(h[121:].astype(float)/hs)[0]
        assert np.max(abs(V[i]-direct))<1e-7
    k=(np.fft.fftfreq(N)*N).astype(int);pp=[]
    for p0 in range(2,55):
        if all(p0%i for i in range(2,isqrt(p0)+1)):
            a0=p0
            while a0<=54:pp.append((a0,p0));a0*=p0
    assert len(pp)==24
    ar=sum(2*np.log(p0)/np.sqrt(a0)*np.cos(np.pi*k*np.log(a0)/4) for a0,p0 in pp)
    mult=1+1.2*(7.98-ar)
    for jj,aa in zip(rj,alpha.astype(float)/1e8):
        rp=int(jj)//2;rn=(-rp)%N;assert 0<=rp<N//2
        mult[rp]+=aa/(1-aa)
        if rn!=rp:mult[rn]+=aa/(1-aa)
    assert np.max(abs(mult-mult[(-np.arange(N))%N]))<1e-10
    xx=-4+(np.arange(N)+.5)*8/N;mask=abs(xx)<2;assert np.allclose(xx[mask],xv,atol=1e-14,rtol=0)
    def apply(v,m):
        z=np.zeros(N);z[mask]=v
        return ifft(fft(z)*m).real[mask]
    op=LinearOperator((nc,nc),matvec=lambda v:apply(v,mult),dtype=float)
    pre=LinearOperator((nc,nc),matvec=lambda v:apply(v,1/np.maximum(mult,1)),dtype=float)
    I=np.empty_like(V);rr=[]
    for i in range(n):
        I[:,i],info=cg(op,V[:,i],M=pre,rtol=3e-11,maxiter=400)
        rel=float(np.linalg.norm(op.matvec(I[:,i])-V[:,i])/np.linalg.norm(V[:,i]));assert info==0 and rel<2e-9
        rr.append(rel);print('restricted inverse',i+1,'/',n,flush=True)
    gram=sym(V.T@I*dx);H2=I.T@I*dx
    M=sym(np.array(E-penalty,float)-(gram+float(delta*(1+t))*H2)/float(mu)-float(energy_radius)*np.eye(n))
    eig=np.linalg.eigvalsh(M);R=10**12;step=np.rint(I*R).astype(np.int64)
    response=out/'inverse-proposal.npz';np.savez_compressed(response,step=step,step_scale=str(R),cells=nc,G=gram,H2=H2,comparison=M,eigenvalues=eig)
    r.update(status='PASS_RECEIVER' if eig[0]>0 else 'STOP_REFINED_SCREEN',sampled={'cells':nc,'minimum_eigenvalue':float(eig[0]),'positive_count':int(sum(eig>0)),
        'max_relative_residual':max(rr),'response_sha256':sha(response.read_bytes())},disposition='directed continuous inverse acceptance required' if eig[0]>0 else 'refined sample not positive; retain prior admitted ranks')
    save();print(json.dumps(r['sampled'],indent=2),flush=True)
except Exception as e:
    import traceback
    r.update(last_completed_status=r['status'],status='FAILED',error=repr(e),traceback=traceback.format_exc());save();raise
