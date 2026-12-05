"""R4.27: preserve exact five-column receiver, refine sampled inverse proposal only."""
import hashlib,json,sys
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
from scipy.fft import idct,fft,ifft
from scipy.sparse.linalg import LinearOperator,cg
ev,out=map(Path,sys.argv[1:]);out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def sym(a):return (a+a.T)/2
def fr(a):return np.vectorize(lambda x:F(str(x)),otypes=[object])(a)
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
r={'status':'INCOMPLETE','scope':'refined sampled inverse proposal for unchanged R4.23 receiver; no continuous acceptance','conditional_index':203}
save()
try:
    raw=(ev/'result.json').read_bytes()
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='cd16f71291a9a321c605ae15e5f54d9833a6b4e1'
    rec=json.loads(raw);assert rec['status']=='PASS_RECEIVER' and rec['columns']==5
    raw=(ev/'receiver.npz').read_bytes();assert sha(raw)==rec['receiver_sha256']=='bda3b374da5258668f4403f12729810332812c24f6275c691c4e6c1a76427e3d'
    v=np.load(ev/'receiver.npz',allow_pickle=False)
    n=5;ms=v['ms'];yc=v['neumann'];S=int(v['neumann_scale'])
    j=v['trig_indices'];tc=v['trig_center'];G=int(v['trig_scale'])
    pc=v['pole_coeff'];hs=int(v['pole_scale'])
    rj=v['surplus_indices'];alpha=v['surplus_weights']
    assert yc.shape==(8193,n) and tc.shape==(5081,n) and pc.shape==(1,n)
    assert np.array_equal(ms,np.arange(0,16385,2)) and len(rj)==1890 and int(v['parity'])==0
    E=fr(v['E']);penalty=fr(v['penalty']);mu,delta,t,energy_radius=[F(str(v[k])) for k in ('mu','delta','t','energy_error')]
    assert mu==F(17,10000) and delta==F(2,25) and t==F(1,8)
    # Independent finer sampled even inverse; not a continuous certificate.
    nc=262144;N=2*nc;dx=4/nc;xv=-2+(np.arange(nc)+.5)*dx
    vv=np.zeros((nc,n));vv[ms]=yc.astype(float)/S;V=idct(vv,type=2,norm='ortho',axis=0)*np.sqrt(nc/4)
    phase0=np.exp(1j*(-np.pi/2+np.pi/(4*nc))*j);factor=np.where(j==0,1/np.sqrt(8),.5)
    z=np.zeros((4*nc,n),complex);np.add.at(z,j%(4*nc),tc.astype(float)/G*(phase0*factor)[:,None])
    V+=(ifft(z,axis=0)*4*nc).real[nc//2:nc//2+nc]
    V+=np.cosh(xv/2)[:,None]*(pc.astype(float)/hs)
    for i in (0,17,nc//2,nc-1):
        ph=np.cos(ms*np.pi*(xv[i]+2)/4)/np.sqrt(2);ph[0]=.5
        direct=ph@(yc.astype(float)/S)+(np.cos(j*np.pi*xv[i]/8)*factor)@(tc.astype(float)/G)+np.cosh(xv[i]/2)*(pc.astype(float)/hs)[0]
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
    r.update(status='PASS_REFINED_PROPOSAL' if eig[0]>0 else 'STOP_REFINED_SCREEN',receiver_sha256=rec['receiver_sha256'],coordinates_sha256=rec['coordinates_sha256'],source_receiver_commit='8c40f199da27b62f2bf3dad62374d66b3a50df44',columns=n,sampled={'cells':nc,'minimum_eigenvalue':float(eig[0]),'positive_count':int(sum(eig>0)),'max_relative_residual':max(rr),'response_sha256':sha(response.read_bytes())},disposition='directed continuous refinement required' if eig[0]>0 else 'investigate refined sampled screen')
    save();print(json.dumps(r['sampled'],indent=2),flush=True)
except Exception as e:
    import traceback
    r.update(status='FAILED',error=repr(e),traceback=traceback.format_exc());save();raise
