"""R3.2b sampled retained-M Gram shard; inherited R3.2a inventory authentication.
No directed inverse certificate or rank admission.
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
    import os
    shard=int(os.environ['SHARD']);assert 0<=shard<4
    lo=623*shard//4;hi=623*(shard+1)//4
    nc=65536;N=2*nc;dx=4/nc
    x=-2+(np.arange(nc)+.5)*dx
    B=np.empty((nc,623),dtype=float,order='F')
    for l in range(0,503,8):
        h=min(l+8,503);v=np.zeros((nc,h-l))
        v[ms]=Y[:,l:h].astype(float)/10**12
        B[:,l:h]=idct(v,type=2,norm='ortho',axis=0)*np.sqrt(nc/4)
    for l in range(0,119,8):
        h=min(l+8,119);v=np.zeros((4*nc,h-l),complex)
        phase0=np.exp(1j*(-np.pi/2+np.pi/(4*nc))*j)
        np.add.at(v,j%(4*nc),coeff[:,l:h]*phase0[:,None]/2)
        B[:,503+l:503+h]=(np.fft.ifft(v,axis=0)*4*nc).imag[nc//2:nc//2+nc]
    B[:,-1]=np.sinh(x/2)
    for i in (0,17,nc//2,nc-1):
        assert np.max(abs(B[i,503:622]-np.sin(j*np.pi*x[i]/8)@coeff/2))<1e-6
    ids=[0,118,119,486,487,502]
    v=Y[:,ids].astype(float)/1e12
    assert np.max(abs(B[:,ids].T@B[:,ids]*dx-v.T@v))<1e-7
    del Y,v
    assert np.linalg.eigvalsh(B[:,503:].T@B[:,503:]*dx)[0]>1
    # Source exact surplus labels and parameters from the previously frozen W02 inputs.
    wdir=root/'receiver-evidence/custody/w02-int/frozen-receiver/500'
    wrec=json.loads((wdir/'result.json').read_text());assert wrec['status']=='PASS'
    w=npz(read(wdir/'receiver.npz','834d894be2bdac4bf7851d18862b203e7b234a68b6116f7d7d00a9c781929dac'))
    rj=w['surplus_indices'].astype(int);alpha=w['surplus_weights'].astype(float)/1e8
    assert len(rj)==1882 and len(set(map(int,rj)))==1882 and np.all(rj%2==1) and np.all((alpha>0)&(alpha<1))
    delta=float(F(str(w['delta'])));t=float(F(str(w['t'])));assert delta>0 and t>0
    oldw={x['block']:float(F(x['weight'])) for x in wrec['exact_receiver']['weights']}
    weights=np.array([oldw[x['name']] for x in blocks]);assert np.all(weights>0);weights/=sum(weights)
    # Physical compression of actual sampled M; do not clamp its signed
    # multiplier. Only the positive auxiliary preconditioner is clamped.
    k=(np.fft.fftfreq(N)*N).astype(int)
    jpos=2*np.arange(N//2)+1
    pp=[]
    for p0 in range(2,55):
        if all(p0%i for i in range(2,isqrt(p0)+1)):
            n=p0
            while n<=54:pp.append((n,p0));n*=p0
    assert len(pp)==24
    ar=sum(2*np.log(p0)/np.sqrt(n)*np.cos(np.pi*jpos*np.log(n)/8) for n,p0 in pp)
    mult=1+1.2*(7.98-ar[np.abs(2*k+1)//2])
    rp=rj//2;rn=(-rp-1)%N
    mult[rp]+=alpha/(1-alpha);mult[rn]+=alpha/(1-alpha)
    xx=-4+(np.arange(N)+.5)*8/N;mask=abs(xx)<2
    assert np.allclose(xx[mask],x,atol=1e-14,rtol=0)
    phase=np.exp(1j*np.pi*xx/8)
    def apply(v,m):
        z=np.zeros(N,complex);z[mask]=v/phase[mask]
        return (ifft(fft(z)*m)*phase).real[mask]
    op=LinearOperator((nc,nc),matvec=lambda v:apply(v,mult),dtype=float)
    pre=LinearOperator((nc,nc),matvec=lambda v:apply(v,1/np.maximum(mult,1)),dtype=float)
    rng=np.random.default_rng(311)
    for _ in range(3):
        v=rng.normal(size=nc);u=rng.normal(size=nc)
        assert abs(v@op.matvec(u)-u@op.matvec(v))<1e-7*max(1,abs(v@op.matvec(u)))
        assert v@op.matvec(v)>0
    # Checkpoint each 16 inverse responses as disposable producer artifacts;
    # permanent shard includes G and residual receipts. Aggregate H2 is permanent.
    U=np.empty((nc,hi-lo),order='F')
    rr=[]
    for i in range(lo,hi):
        v=B[:,i];u,info=cg(op,v,M=pre,rtol=3e-11,maxiter=400)
        rel=float(np.linalg.norm(op.matvec(u)-v)/np.linalg.norm(v))
        assert info==0 and rel<2e-9,(i,info,rel)
        U[:,i-lo]=u;rr.append(rel)
        if (i-lo+1)%16==0 or i==hi-1:
            p=out/f'response-{i-lo+1:03d}.npy'
            # Store only the newly completed group, no repeated cumulative copies.
            beg=((i-lo)//16)*16
            np.save(p,U[:,beg:i-lo+1])
            r.update(status='SOLVING',lo=lo,hi=hi,completed=i-lo+1,max_residual=max(rr));save()
            print('shard',shard,'completed',i-lo+1,'/',hi-lo,'max residual',max(rr),flush=True)
    G=B.T@U*dx
    assert np.isfinite(G).all()
    path=out/'metric-shard.npz';np.savez_compressed(path,G=G,lo=lo,hi=hi,residual=np.array(rr))
    model=out/'model.npz'
    np.savez_compressed(model,A=A,K=K,D=D,Xg=Xg,delta=delta,t=t,head_error=float(F(hr['head_radius'])),
        weights=weights,allowances=np.array([float(F(x['allowance'])) for x in blocks]),
        bounds=np.array([[x['lo'],x['hi']] for x in blocks]))
    r.update(status='PASS_SHARD',lo=lo,hi=hi,cells=nc,completed=hi-lo,max_residual=max(rr),
        metric_sha256=sha(path.read_bytes()),model_sha256=sha(model.read_bytes()),
        response_parts=[{'file':p.name,'sha256':sha(p.read_bytes())} for p in sorted(out.glob('response-*.npy'))],
        disposition='sampled inverse response only; response groups temporary CI artifacts, permanent assembled G/H2 required')
    save()
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
