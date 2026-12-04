"""R3.3a exact 33-column receiver and finer sampled inverse proposal.
No continuous inverse certificate or rank admission.
"""
import hashlib,io,json,sys
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
from scipy.fft import dct
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p,h,git=False):
    b=p.read_bytes();assert (blob(b) if git else sha(b))==h,p;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def rat(a):return np.vectorize(lambda x:float(F(str(x))),otypes=[float])(a)
def matrix(a,k):
    return np.vectorize(lambda x:float(F(int(x),int(a[k+'_scale']))),otypes=[float])(a[k])
def sqrtup(x,g=10**40):
    assert x>=0
    q=isqrt(x.numerator*g*g//x.denominator)
    return F(q+(F(q*q,g*g)<x),g)
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
r={'status':'INCOMPLETE','scope':'authenticated directed action inventory; sampled projection and joint residual proposals only; no positivity or rank admission'}
save()
try:
    def stage(s,pin):
        p=root/'custody'/s/'generated';m=read(p/'sha256.txt',pin,True)
        h={n.removeprefix('./'):v for v,n in (l.split(maxsplit=1) for l in m.decode().splitlines())}
        return lambda n:read(p/n,h[n])
    eg=stage('eg','06805c7f3bb20286f42ef00627937990cb9bf308')
    en=stage('en','d84732c72265bfa30f86463f8108c9e39f62880e')
    eh=json.loads(eg('extension.json'));ext=json.loads(en('extension.json'))
    assert ext['cutoff']==65536 and ext['physical_columns']==368 and ext['physical_blocks'][:-1]==eh['physical_blocks']
    ms=np.arange(1,65536,2);head=npz(eg('odd_head_full.npz'));p=npz(en('merged/odd_combined_projection.npz'))
    assert np.array_equal(head['indices'],ms) and head['Y'].shape==(32768,119)
    assert p['Y'].shape==(8192,487) and np.array_equal(p['Y'][:,:119],head['Y'][:8192])
    assert int(head['scale'])==int(p['Yscale'])==10**12
    def chunks(load,entries,pre,width):
        arr=[];ii=[]
        for c in entries:
            lo,hi=c['lo'],c['hi'];a=npz(load(f'{pre}odd_U_{lo}_{hi}.npz'))
            j=np.arange(lo,hi+1,2);assert np.array_equal(a['indices'],j) and a['Y'].shape==(len(j),width) and int(a['scale'])==10**12
            arr.append(a['Y']);ii.extend(j.tolist())
        return np.vstack(arr),np.array(ii)
    old,i=chunks(eg,eh['new_chunks'],'',352);assert np.array_equal(i,ms[8192:])
    new,i=chunks(en,ext['new_chunks'],'new/',16);assert np.array_equal(i,ms) and np.array_equal(new[:8192],p['Y'][:,471:])
    Y=np.column_stack([head['Y'],np.vstack([p['Y'][:,119:471],old]),new]);del old,new
    assert Y.shape==(32768,487) and np.array_equal(Y[:8192],p['Y'])
    kr=[];ke=F(0);tau=None
    pins={1:'646bfecf2d57ec57ba4c5d8b668b0cd336ad7b59',16385:'7aaec2b7480f78c838b14bf66d32b1dcbcf19227',32769:'1d49d6bbab99eb47c02f07f14d6fcb4cb983ff16',49153:'d2f3bc09e8eff4ac152f5df50c65ec765e4246ab'}
    for lo,pin in pins.items():
        p0=root/f'kernel-{lo}/custody/w02-int/kernel-action/{lo}'
        krec=json.loads(read(p0/'result.json',pin,True));assert krec['status']=='PASS'
        k=npz(read(p0/f"odd_U_{lo}_{krec['hi']}.npz",krec['action']['sha256']))
        assert np.array_equal(k['indices'],np.arange(lo,krec['hi']+1,2)) and int(k['scale'])==10**12 and k['Y'].shape==(8192,16)
        kr.append(k['Y']);ke+=F(krec['action']['finite_action_error'])
        if lo==1:tau=F(krec['tail']['squared_upper'])
    Y=np.column_stack([Y,np.vstack(kr)]);del kr
    assert Y.shape==(32768,503) and tau is not None and Y.dtype==np.int64
    blocks=[{'name':'head','lo':0,'hi':119,'allowance':str(F(ext['head_error'])+sqrtup(F(ext['head_tail'])))}]
    for c in ext['physical_blocks']:
        blocks.append({'name':c['stage'],'lo':119+c['lo'],'hi':119+c['hi'],'allowance':c['allowance']})
    blocks.append({'name':'kernel','lo':487,'hi':503,'allowance':str(ke+sqrtup(tau))})
    assert blocks[0]['lo']==0 and blocks[-1]['hi']==503 and all(a['hi']==b['lo'] for a,b in zip(blocks,blocks[1:]))
    assert all(F(c['allowance'])>=0 for c in blocks)
    # Canonical contiguous byte-order digest; raw matrix can be reconstructed
    # exactly from the immutable shards, no second 132MB repository copy.
    yhash=sha(np.ascontiguousarray(Y,dtype='<i8').tobytes())
    assert yhash=='1f651dc8f79bf35dff06bd201a73143ef2cf8d8712fe66de5a007adfce40ef2f', 'authenticated action inventory drift'
    r.update(status='ACTION_INVENTORY_PASS',rows=32768,columns=503,cutoff=65536,scale='1000000000000',
             action_int64_little_endian_sha256=yhash,blocks=blocks)
    save();print('PASS 32768 x 503 action inventory',yhash,flush=True)
    # Authenticate literal full A and original K,D, plus frozen Galerkin X.
    hdir=root/'head-evidence/custody/w02-int/r31-head'
    hr=json.loads(read(hdir/'result.json','d06c9e9321c8e1141653e9e9a61ad0e82b1beea7',True))
    assert hr['status']=='PASS_ATTACHMENT' and not hr['frozen_negative_candidates'] and not hr['new_negative_candidates']
    a=npz(read(hdir/'head-energy.npz',hr['head_sha256']))
    jp=npz(read(hdir/'joint-finite-energy.npz',hr['joint_sha256']))
    A=matrix(a,'A') if 'A_scale' in a else np.vectorize(lambda x:float(F(int(x),int(a['scale']))),otypes=[float])(a['A'])
    edir=root/'direct-evidence/custody/w02-int/direct-energy'
    dr=json.loads(read(edir/'result.json','a532b10186e270f9fab142bc2e83bdf704bd9971',True))
    e=npz(read(edir/'direct-energy.npz',dr['output_sha256']))
    K=np.vstack([matrix(e,'K'),matrix(e,'kernel_K')])
    D=np.block([[matrix(e,'D'),matrix(e,'kernel_Dcross').T],[matrix(e,'kernel_Dcross'),matrix(e,'kernel_Dnew')]])
    Xg=np.vectorize(lambda x:float(F(int(x),int(jp['Xscale']))),otypes=[float])(jp['X'])
    assert A.shape==(119,119) and K.shape==(384,119) and D.shape==(384,384) and Xg.shape==(384,119)
    # Recover all 119 true TN coordinates, rather than only historical SVD115.
    dd=root/'dictionary-evidence/custody/w02-int/exceptional-dictionary'
    drec=json.loads(read(dd/'result.json','bf42a71bdd42de31b1185264837f4cd30e8ea6d7',True))
    pd=npz(read(dd/'physical_dictionary.npz',drec['source']['dictionary_sha256']))
    ex=npz(read(dd/'exceptional.npz',drec['source']['exceptional_sha256']))
    j=pd['indices'];assert len(j)==5143 and len(set(map(int,j)))==5143 and all(int(k)>0 and int(k)%2 for k in j)
    coeff=np.sqrt(pd['weights'].astype(float)/int(pd['weight_scale']))[:,None]*np.vectorize(lambda x:float(F(int(x),int(ex['scale']))),otypes=[float])(ex['E'])
    assert coeff.shape==(5143,119)
    from scipy.fft import idct,fft,ifft
    from scipy.sparse.linalg import LinearOperator,cg
    def obj(a):return np.vectorize(int,otypes=[object])(a)
    def dyadic(a):
        b=[float(x).as_integer_ratio() for x in a.flat];s=max(y for x,y in b)
        return np.array([x*(s//y) for x,y in b],object).reshape(a.shape),s
    def fm(a,s):return np.vectorize(lambda x:F(int(x),s),otypes=[object])(a)
    def opnorm(a,s):
        g=a.T@a
        return sqrtup(F(max(sum(abs(int(x)) for x in row) for row in g),s*s))
    def rows(a):return max(sum(abs(x) for x in row) for row in a)
    def strs(a):return np.array(a,dtype=str)
    md=root/'metric-evidence/custody/w02-int/r32b-aggregate'
    mrec=json.loads(read(md/'result.json','e214a8438770e37dcc6c807a7299c1e88e65b550',True))
    assert mrec['status']=='PASS_SCREEN' and mrec['selected']['above_1e-6']==33
    assert mrec['gram_sha256']=='539e008920fa7c03283bdaf09f06edc3c879d28fcc2025fcb9d598e275cb5261'
    bank=npz(read(md/'sampled-metric-bank.npz',mrec['gram_sha256']))
    pr=npz(read(md/'joint-metric-proposal.npz',mrec['proposal_sha256']))
    assert pr['Q'].shape==(119,119) and pr['X'].shape==(384,119) and pr['shift'].shape==(120,119)
    assert pr['eigenvalues'][32]>1e-5
    n=33;Q=pr['Q'][:,:n];q,qs=dyadic(Q);x,xs=dyadic(pr['X']@Q);h,hs=dyadic(pr['shift']@Q)
    gram=fm(q.T@q,qs*qs);defect=rows(gram-np.eye(n,dtype=object));assert defect<1
    # Freeze rational trial coefficients exactly. No orthogonality of the
    # floating proposal is assumed for acceptance; Q must be injective.
    den=qs*xs;Z=np.vstack([q*xs,x*qs]);assert Z.shape==(503,n)
    S=10**18
    yc=np.vstack([obj(Y[i:i+256])@Z*S//(den*10**12) for i in range(0,len(ms),256)])
    assert yc.shape==(32768,n)
    rounding=F(isqrt(yc.size)+1,S);del Y
    # Full literal BK TN span (not the old reduced SVD). Directed square
    # roots of positive weights. Exact pole coefficient separate.
    G=10**50;ee=obj(ex['E']);es=int(ex['scale']);ws=int(pd['weight_scale']);ww=obj(pd['weights'])
    v=ee@h[:119];denh=es*hs
    wr=np.array([isqrt(int(z)*G*G//ws) for z in ww],object)
    l=np.minimum(wr[:,None]*v,(wr[:,None]+1)*v)//denh
    u=-((-np.maximum(wr[:,None]*v,(wr[:,None]+1)*v))//denh)
    tc=(l+u)//2
    tr=sqrtup(F(sum(int(z)**2 for z in np.maximum(tc-l,u-tc).flat),G*G))
    rep=tr+rounding
    delta=F(float(mrec['selected']['delta']));t=F(float(mrec['selected']['t']));mu=F(53,10000)
    assert delta>0 and t>0
    # Positive rational budget weights, reallocate based on exact trial
    # operator norm upper bounds; representation error included explicitly.
    terms=[(b['name'],F(b['allowance']),Z[b['lo']:b['hi']],den) for b in blocks]
    terms.append(('representation',rep,np.eye(n,dtype=object),1))
    vals=[max(F(1,10**30),v*opnorm(m,s)) for _,v,m,s in terms]
    total=sum(vals);weights=[v/total for v in vals];assert sum(weights)==1
    budget=np.zeros((n,n),object)
    for (_,v,m,s),weight in zip(terms,weights):
        budget+=v*v/weight*fm(m.T@m,s*s)
    penalty=(1+1/delta)*budget/mu
    # Actual original signed energy, including the newly attached A. Only
    # head norm error and directed mixed/corrector errors, no old eps added.
    ac=obj(a['A']);asc=int(a['scale']);ea=F(str(a['error']))
    E=fm(q.T@ac@q,qs*asc*qs);er=opnorm(q,qs)**2*ea
    L=x[:368];U=x[368:]
    for name,m,v,mscale,vscale,mix in [
        ('K',L,q,xs,qs,True),('D',L,L,xs,xs,False),
        ('kernel_K',U,q,xs,qs,True),('kernel_Dcross',U,L,xs,xs,True),('kernel_Dnew',U,U,xs,xs,False)]:
        mm=obj(e[name]);ss=int(e[name+'_scale']);rad=F(str(e[name+'_error']))
        z=fm(m.T@mm@v,mscale*ss*vscale)
        E+=z+z.T if mix else (z+z.T)/2
        er+=(2 if mix else 1)*opnorm(m,mscale)*opnorm(v,vscale)*rad
    assert np.array_equal(E,E.T) and np.array_equal(penalty,penalty.T)
    wdir=root/'receiver-evidence/custody/w02-int/frozen-receiver/500'
    w=npz(read(wdir/'receiver.npz','834d894be2bdac4bf7851d18862b203e7b234a68b6116f7d7d00a9c781929dac'))
    rj=w['surplus_indices'].astype(int);alpha=w['surplus_weights'].astype(float)/1e8
    assert len(rj)==1882 and len(set(map(int,rj)))==1882 and np.all(rj%2==1) and np.all((alpha>0)&(alpha<1))
    dest=out/'receiver.npz'
    np.savez_compressed(dest,ms=ms,neumann=strs(yc),neumann_scale=str(S),trig_indices=j,trig_center=strs(tc),trig_scale=str(G),
        pole_coeff=strs(h[119:]),pole_scale=str(hs),E=strs(E),energy_error=str(er),D=strs(budget),penalty=strs(penalty),
        mu=str(mu),delta=str(delta),t=str(t),surplus_indices=w['surplus_indices'],surplus_weights=w['surplus_weights'])
    coord=out/'trial-coordinates.npz';np.savez_compressed(coord,Q=strs(q),Qscale=str(qs),X=strs(x),Xscale=str(xs),
        shift=strs(h),shift_scale=str(hs),weights=strs(weights),trig_error=str(tr),rounding=str(rounding))
    r.update(status='RECEIVER_ATTACHED',columns=n,receiver_sha256=sha(dest.read_bytes()),coordinates_sha256=sha(coord.read_bytes()),
        Q_gram_defect=str(defect),representation_radius=str(rep),energy_radius=str(er),penalty_row_upper=str(rows(penalty)),
        weights=[{'block':name,'weight':str(weight),'allowance':str(v)} for (name,v,_,_),weight in zip(terms,weights)])
    save();print('PASS exact 33-column receiver',float(er),float(rows(penalty)),flush=True)
    # One restricted sampled solve per candidate column at twice the
    # producer resolution; actual continuous transport is separate.
    nc=131072;N=2*nc;dx=4/nc
    v=np.zeros((nc,n));v[ms]=yc.astype(float)/S
    V=idct(v,type=2,norm='ortho',axis=0)*np.sqrt(nc/4);del v
    xv=-2+(np.arange(nc)+.5)*dx
    phase0=np.exp(1j*(-np.pi/2+np.pi/(4*nc))*j)
    for lo in range(0,n,8):
        hi=min(lo+8,n);z=np.zeros((4*nc,hi-lo),complex)
        np.add.at(z,j%(4*nc),tc[:,lo:hi].astype(float)/G*phase0[:,None]/2)
        V[:,lo:hi]+=(ifft(z,axis=0)*4*nc).imag[nc//2:nc//2+nc]
    V+=np.sinh(xv/2)[:,None]*(h[119:].astype(float)/hs)
    k=(np.fft.fftfreq(N)*N).astype(int);jpos=2*np.arange(N//2)+1
    pp=[]
    for p0 in range(2,55):
        if all(p0%i for i in range(2,isqrt(p0)+1)):
            z=p0
            while z<=54:pp.append((z,p0));z*=p0
    assert len(pp)==24
    ar=sum(2*np.log(p0)/np.sqrt(z)*np.cos(np.pi*jpos*np.log(z)/8) for z,p0 in pp)
    mult=1+1.2*(7.98-ar[np.abs(2*k+1)//2]);rp=rj//2;rn=(-rp-1)%N
    mult[rp]+=alpha/(1-alpha);mult[rn]+=alpha/(1-alpha)
    xx=-4+(np.arange(N)+.5)*8/N;mask=abs(xx)<2
    assert np.allclose(xx[mask],xv,atol=1e-14,rtol=0)
    phase=np.exp(1j*np.pi*xx/8)
    def apply(v,m):
        z=np.zeros(N,complex);z[mask]=v/phase[mask]
        return (ifft(fft(z)*m)*phase).real[mask]
    op=LinearOperator((nc,nc),matvec=lambda v:apply(v,mult),dtype=float)
    pre=LinearOperator((nc,nc),matvec=lambda v:apply(v,1/np.maximum(mult,1)),dtype=float)
    I=np.empty_like(V);rr=[]
    for i in range(n):
        I[:,i],info=cg(op,V[:,i],M=pre,rtol=3e-11,maxiter=400)
        rel=float(np.linalg.norm(op.matvec(I[:,i])-V[:,i])/np.linalg.norm(V[:,i]))
        assert info==0 and rel<2e-9,(i,info,rel)
        rr.append(rel)
        if i%8==0:print('restricted inverse proposal',i,flush=True)
    gram=V.T@I*dx;gram=(gram+gram.T)/2;H2=I.T@I*dx
    M=np.array(E-penalty,float)-(gram+float(delta*(1+t))*H2)/float(mu)-float(er)*np.eye(n)
    eig=np.linalg.eigvalsh((M+M.T)/2)
    R=10**12;step=np.rint(I*R).astype(np.int64)
    response=out/'inverse-proposal.npz'
    np.savez_compressed(response,step=step,step_scale=str(R),cells=nc,G=gram,H2=H2,comparison=M,eigenvalues=eig)
    r.update(status='PASS_RECEIVER',sampled={'cells':nc,'minimum_eigenvalue':float(eig[0]),'positive_count':int(sum(eig>0)),
        'max_relative_residual':max(rr),'response_sha256':sha(response.read_bytes())},
        disposition='directed continuous inverse acceptance required' if eig[0]>0 else 'STOP; refined sampled comparison not positive; retain old 32')
    save();print(json.dumps(r['sampled'],indent=2),flush=True)
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
