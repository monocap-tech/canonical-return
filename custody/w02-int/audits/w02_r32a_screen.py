"""R3.2a authenticate all odd action rows and propose joint residual-aware trials.
Sampled projection/optimization only. No new certificate or rank.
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
    Y=Y.astype(float)/10**12
    G=Y.T@Y;G=(G+G.T)/2
    mu=53/10000
    def energy(X):
        z=A+K.T@X+X.T@K+X.T@D@X
        return (z+z.T)/2
    def metric(P,X):
        Z=np.vstack([np.eye(119),X]);z=Z.T@P@Z
        return (z+z.T)/2
    def report(P,X):
        E=energy(X);R=metric(P,X);C=E-R/mu;C=(C+C.T)/2
        v,Q=np.linalg.eigh(C)
        return {'positive_proxy_count':int(sum(v>0)),'proxy32':float(v[-32]),'proxy33':float(v[-33]),
                'proxy48':float(v[-48]),'proxy87':float(v[-87]),'min':float(v[0]),'max':float(v[-1]),
                'trace':float(np.trace(C))},v,Q
    def project(nc):
        N=4*nc;dx=4/nc;offset=N//8
        x=-2+(np.arange(nc)+.5)*dx
        Z=np.empty((nc,120))
        phase=np.exp(1j*(-np.pi/2+np.pi/N)*j)
        # Original frequency enters phase; only DFT bin is folded.
        covered=[]
        for l in range(0,119,8):
            stop=min(l+8,119)
            z=np.zeros((N,stop-l),complex)
            np.add.at(z,j%N,coeff[:,l:stop]*phase[:,None]/2)
            target=Z[:,l:stop]
            values=(np.fft.ifft(z,axis=0)*N).imag[offset:offset+nc]
            assert target.shape==values.shape==(nc,stop-l)
            target[:]=values
            covered.extend(range(l,stop))
        assert covered==list(range(119))
        Z[:,-1]=np.sinh(x/2)
        # Cross-check literal sampled sine evaluation at a few cells.
        for i in (0,17,nc//2,nc-1):
            direct=np.sin(j*np.pi*x[i]/8)@coeff/2
            assert np.max(abs(Z[i,:119]-direct))<1e-6
        Q,R=np.linalg.qr(Z,mode='reduced')
        assert np.min(abs(np.diag(R)))>1e-5 and np.max(abs(Q.T@Q-np.eye(120)))<1e-10
        # DCT on midpoint physical grid: orthonormal Neumann coefficients.
        T=dct(Q,type=2,axis=0,norm='ortho')[ms,:]
        B=T.T@Y;P=G-B.T@B;P=(P+P.T)/2
        return P,{'cells':nc,'constraint_rank_proposal':120,'sample_gram_min':float(np.linalg.eigvalsh(Z.T@Z*dx)[0]),
                 'projected_gram_min':float(np.linalg.eigvalsh(P)[0])}
    P0,d0=project(65536);P,d1=project(131072)
    drift=float(np.linalg.norm(P-P0,2));r.update(sample_controls=[d0,d1],sample_projected_gram_difference=drift);save()
    print('sampled projection complete; operator norm drift',drift,flush=True)
    # Sampled residual-only and signed-energy-aware optima, regularized on
    # equilibrated coordinate scale. No assertion of global optimality.
    scale=1/np.sqrt(np.diag(D));assert np.isfinite(scale).all()
    modes=[('galerkin',Xg)]
    for kind,H,B in [('residual',P[119:,119:],P[119:,:119]),
                     ('signed_minus_scalar',P[119:,119:]/mu-D,P[119:,:119]/mu-K)]:
        H=(H+H.T)/2;he=scale[:,None]*H*scale[None,:];be=scale[:,None]*B
        ev,V=np.linalg.eigh(he);top=max(1,float(abs(ev).max()))
        for rel in (1e-4,1e-6,1e-8):
            ridge=max(rel*top,-float(ev[0])+rel*top)
            X=-scale[:,None]*(V@((V.T@be)/(ev[:,None]+ridge)))
            assert np.isfinite(X).all()
            modes.append((kind+'_'+str(rel),X))
    reports=[];candidates=[]
    for name,X in modes:
        rr,v,Q=report(P,X);rr0,_,_=report(P0,X)
        rr.update(name=name,coarse=rr0,corrector_frobenius=float(np.linalg.norm(X)))
        reports.append(rr);candidates.append((X,v,Q))
    # Candidate selection is exploratory; rank is not a certified result.
    idx=max(range(len(reports)),key=lambda i:(reports[i]['positive_proxy_count'],reports[i]['proxy33']))
    X,v,Q=candidates[idx];Q=Q[:,::-1];v=v[::-1]
    # Freeze exact binary64 proposal and sample matrices, for future directed
    # receiver construction. All 119 columns retained, not only chosen rank.
    p=out/'joint-residual-proposal.npz'
    np.savez_compressed(p,X=X,Q=Q,eigenvalues=v,P=P,Pcoarse=P0,unprojected=G,
                        mode_names=np.array([a for a,_ in modes]),responses=np.stack([x for _,x in modes]))
    r.update(status='PASS_SCREEN',selected=reports[idx],reports=reports,proposal_sha256=sha(p.read_bytes()),
             disposition='sampled candidate only; next freeze exact receiver and directed metric transport or change response if no credible gain')
    save();print(json.dumps({'selected':reports[idx],'sample_drift':drift},indent=2),flush=True)
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
