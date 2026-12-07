"""R5.1: R4.28 frozen continuous producer, original Git blob c44f0724e88f9c15f4e9915cd105810afe3c7e7a. Replace all floating Gram products by checked integer CRT. Compare regenerated arrays with literal R4.28 checkpoint. Not independent analytic proof."""
import hashlib,json,pathlib,io,os,sys,traceback
from fractions import Fraction as F
from math import isqrt,factorial
import numpy as np
P=pathlib.Path
out=P('custody/w02-int/r51-even-continuous-exact');out.mkdir(parents=True,exist_ok=True)
ev=P('receiver-evidence/custody/w02-int/r423-even-receiver')
n=5
def sha(b):return hashlib.sha256(b).hexdigest()
def gitsha(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p,h,git=False):
    b=p.read_bytes();assert (gitsha(b) if git else sha(b))==h,p;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def obj(a):return np.vectorize(int,otypes=[object])(a)
def fr(a):return np.vectorize(lambda x:F(str(x)),otypes=[object])(a)
def rat(a,s):return np.vectorize(lambda x:F(int(x),s),otypes=[object])(a)
def rows(a):return max(sum(abs(x) for x in row) for row in a)
def sqrtup(x,g=10**35):
    assert x>=0
    q=isqrt(x.numerator*g*g//x.denominator)
    return F(q+(F(q*q,g*g)<x),g)
def i64(a):
    assert max(abs(int(x)) for x in a.flat)<2**62
    return a.astype(np.int64)
def prime(k):
    return k>1 and all(k%d for d in range(2,isqrt(k)+1))
def gram(A,B=None):
    if B is None:B=A
    assert A.dtype==B.dtype==np.int64 and len(A)==len(B)
    bound=len(A)*max(abs(int(x)) for x in A.flat)*max(abs(int(x)) for x in B.flat)
    # CRT product exceeds twice the absolute bound, giving unique signed integers.
    M=1;C=np.zeros((A.shape[1],B.shape[1]),dtype=object);q=2**20+1;used=[]
    while M<=2*bound:
        while not prime(q):q+=2
        assert q<2**21 and len(A)*(q-1)**2<2**63
        # int64 matrix product: all inputs nonnegative residues; EVERY partial
        # sum bounded by len(A)*(q-1)^2. No floating-point arithmetic or BLAS.
        aa=A%q;bb=B%q
        z=(aa.T@bb)%q
        assert z.dtype==np.int64 and np.all((0<=z)&(z<q))
        # Exact object-grid reconstruction, elementwise.
        C+=M*((obj(z)-C)*pow(M,-1,q)%q);M*=q
        used.append(q);q+=2
    C=np.where(C>M//2,C-M,C)
    assert max(abs(int(x)) for x in C.flat)<=bound
    assert int(C[0,0])==sum(int(a)*int(b) for a,b in zip(A[:,0],B[:,0]))
    print('exact CRT gram',A.shape,B.shape,'primes',len(used),flush=True)
    receipt.setdefault('CRT_grams',[]).append({'rows':len(A),'columns':[A.shape[1],B.shape[1]],'absolute_bound':str(bound),'moduli':used,'modulus_product':str(M)});save()
    return C
def sym(a):return (a+a.T)/2
def inflate(A,e):
    assert e>=0
    return A+(2*sqrtup(rows(A))*e+e*e)*np.eye(n,dtype=object)
def young(A,B):
    na=sqrtup(rows(A));nb=sqrtup(rows(B))
    eta=max(F(1,10**20),nb/max(na,F(1,10**20)))
    return (1+eta)*A+(1+1/eta)*B
receipt={'status':'INCOMPLETE','source_commit':os.environ['GITHUB_SHA'],'receiver_evidence':'8c40f199da27b62f2bf3dad62374d66b3a50df44','scope':'directed continuous response to frozen five-column even receiver; R5.1 exact integer Gram regeneration; inherited scalar, source and integration identities'}
def save():(out/'result.json').write_text(json.dumps(receipt,indent=2)+'\n')
try:
    receiver_receipt=json.loads(read(ev/'result.json','cd16f71291a9a321c605ae15e5f54d9833a6b4e1',True));assert receiver_receipt['status']=='PASS_RECEIVER'
    assert receiver_receipt['columns']==n and receiver_receipt['sampled']['positive_count']==n and receiver_receipt['sampled']['minimum_eigenvalue']>0
    assert receiver_receipt['receiver_sha256']=='bda3b374da5258668f4403f12729810332812c24f6275c691c4e6c1a76427e3d'
    v=npz(read(ev/'receiver.npz',receiver_receipt['receiver_sha256']))
    refined=P('refined-evidence/custody/w02-int/r427-even-refined-inverse')
    rr=json.loads(read(refined/'result.json','ace14ea99a4c42348983b06f29d8a8cecfd0ca19',True))
    assert rr['status']=='PASS_REFINED_PROPOSAL' and rr['columns']==n and rr['source_receiver_commit']==receipt['receiver_evidence']
    assert rr['receiver_sha256']==receiver_receipt['receiver_sha256'] and rr['coordinates_sha256']==receiver_receipt['coordinates_sha256']
    assert rr['sampled']['cells']==262144 and rr['sampled']['positive_count']==n and rr['sampled']['minimum_eigenvalue']>0
    assert rr['sampled']['response_sha256']=='051ab60ebd917df2738d8cda480b258ea6a21169a46cc0711c85ac5a67abf5ff'
    b=read(refined/'inverse-proposal.npz',rr['sampled']['response_sha256']);prop=npz(b)
    receipt['refined_evidence']='7354b661dcb5786b456145780fecd1f2dfaa4685'
    U=prop['step'];R=int(prop['step_scale']);nc=int(prop['cells'])
    assert U.dtype==np.int64 and U.shape==(262144,n) and nc==262144 and R==10**12
    assert max(abs(int(x)) for x in U.flat)<2**62
    assert v['neumann'].shape==(8193,n) and v['trig_center'].shape==(5081,n) and v['pole_coeff'].shape==(1,n)
    assert np.array_equal(v['ms'],np.arange(0,16385,2))
    assert receiver_receipt['coordinates_sha256']=='592597da454f68eab1116361f89f02a79f53c5fe2b0290fd2dff30ca583bdf1b'
    coords=npz(read(ev/'trial-coordinates.npz',receiver_receipt['coordinates_sha256']))
    q=obj(coords['Q']);den=int(coords['Qscale']);assert q.shape==(121,n)
    qdef=rows(rat(q.T@q,den*den)-np.eye(n,dtype=object));assert 0<=qdef<1 and qdef==F(receiver_receipt['Q_gram_defect'])
    receipt['sampled_proposal']={'cells':nc,'response_sha256':sha(b),'max_relative_residual':rr['sampled']['max_relative_residual'],'scope':'exact frozen step proposal; no new sampled solve'}
    receipt['coordinates_sha256']=receiver_receipt['coordinates_sha256'];receipt['columns']=n;save()
    del b,prop
    # Double circle [-4,12), physical cells [-2,2). On this circle
    # all even cosine labels are integer Fourier frequencies.
    N=4*nc;offset=N//8;h=F(4,nc);G=10**50
    assert N==1048576 and G%R==0
    src=read(P('kernel-evidence/custody/w02-int/kernel-pilot/bn_energy.py'),'11f2e6aadec7f1997366b50a081bd49e80a4f368b478c41bbec740d629190efa')
    (out/'bn_energy.py').write_bytes(src);sys.path.insert(0,str(out.resolve()))
    from bn_energy import I,D,pi,trig,logi,sqrtint
    def grid(x,g=G):
        l=x.l*g//D;hi=-((-x.h*g)//D);m=(l+hi)//2
        return m,F(max(m-l,hi-m),g)
    # Fixed point roots by exact integer recurrence. If b is within
    # 2/G of a unit root, |z_k-root^k| <= 8N/G for k<=N
    # (geometric bound (1+2/G)^N <=2).
    cr,ce=grid(trig(pi/N,0));ci,ie=grid(trig(pi/N,1))
    assert ce+ie<=F(2,G) and 4*N<G
    tau=F(8*N,G)
    zr=np.empty(N+1,object);zi=np.empty(N+1,object);zr[0]=G;zi[0]=0
    for j in range(N):
        x,y=zr[j],zi[j];zr[j+1]=(x*cr-y*ci)//G;zi[j+1]=(x*ci+y*cr)//G
    assert abs(zr[N]+G)+abs(zi[N])<=2*tau*G
    rev=np.zeros(N,np.int64);k=np.arange(N,dtype=np.int64)
    for j in range(N.bit_length()-1):rev=(rev<<1)|(k&1);k=k>>1
    assert np.array_equal(rev[rev],np.arange(N))
    def fft(A,B):
        # Unnormalised positive DFT with exact integer butterflies.
        # Per-stage max complex error E obeys
        # E' <= 2E+tau*(2^stage*M+E)+2/G.
        # Normalising by 2^stage yields the stated conservative bound.
        M=F(max(abs(int(x)) for x in A.flat)+max(abs(int(x)) for x in B.flat),G)
        bound=F(24)*(tau*(M+1)+F(2,G));assert bound<1
        A=A[rev].copy();B=B[rev].copy()
        m=1
        while m<N:
            X=A.reshape(-1,2*m,A.shape[1]);Y=B.reshape(X.shape)
            ar=X[:,:m,:].copy();ai=Y[:,:m,:].copy()
            br=X[:,m:,:].copy();bi=Y[:,m:,:].copy()
            ix=np.arange(m)*(N//m)
            # Root table stores exp(i*pi*k/N), so exp(2*pi*i*j/(2*m))
            # uses k=j*N/m, not twice that index.
            assert int(ix[-1])<N
            wr=zr[ix][None,:,None];wi=zi[ix][None,:,None]
            c=(br*wr-bi*wi)//G;d=(br*wi+bi*wr)//G
            X[:,:m,:]=ar+c;Y[:,:m,:]=ai+d
            X[:,m:,:]=ar-c;Y[:,m:,:]=ai-d;m*=2
        return A,B,N*bound
    # Independent analytic control: DFT of a unit impulse at cell 1
    # has phase exp(2*pi*i*j/N). Test quadrants and nontrivial bins.
    ca=np.zeros((N,1),object);cb=ca.copy();ca[1,0]=G
    fa,fb,fe=fft(ca,cb)
    for j in (0,1,3,N//4,N//2,3*N//4,N-1):
        c=trig(F(2*j,N)*pi,0);d=trig(F(2*j,N)*pi,1)
        # Independent directed analytic reference, not the root table.
        for value,z in ((int(fa[j,0]),c),(int(fb[j,0]),d)):
            assert F(value,G)-fe<=F(z.h,D) and F(value,G)+fe>=F(z.l,D),(j,value)
    del ca,cb,fa,fb
    receipt['fft_impulse_control']='PASS';save()
    jv=np.r_[2*v['ms'],v['trig_indices']].astype(np.int64);rj=v['surplus_indices'].astype(np.int64)
    assert len(set(rj))==len(rj) and np.all(jv>=0) and np.all(jv%2==0)
    assert np.all(rj>0) and np.all(rj%2==0) and int(v['parity'])==0
    # Neumann, TN and surplus cosine frequencies can coincide; synthesis
    # accumulates them and the derivative Gram merges them literally.
    # Cell averages admit exact aliasing of arbitrary positive labels.
    # Retain the original label in sinc and the derivative Gram;
    # only the DFT bin is reduced modulo N.
    receipt['frequency_support']={'receiver_max':int(max(jv)),'surplus_max':int(max(rj)),'receiver_above_nyquist':int(sum(jv>=N//2)),'surplus_above_nyquist':int(sum(rj>=N//2)),'receiver_alias_collisions':len(jv)-len(set(jv%N)),'surplus_alias_collisions':len(rj)-len(set(rj%N))}
    save()
    aw=list(map(int,v['surplus_weights']));assert all(0<x<10**8 for x in aw)
    pi0,pei=grid(pi);assert pei<=F(1,G)
    jj=np.union1d(jv,rj)
    # Midpoint phase exp(-ij*pi/2+ij*pi/N), and exact cell average
    # sinc(j*pi/N). All j>0 and angle >=3/N.
    phase={};sinc={}
    def register_phase(j):
        j=int(j);q,k=divmod(j,N);sign=(-1)**(q%2)
        x,y=sign*zr[k],sign*zi[k]
        phase[j]=[(x,y),(y,-x),(-x,-y),(-y,x)][j%4]
        sinc[j]=G if j==0 else y*N*G//(pi0*j)
    for j in jj:register_phase(j)
    se=(tau+F(2,G))*N+F(1,G)
    assert se< F(1,10**30)
    def phase_arrays(j):
        z=[phase[int(i)] for i in j]
        return np.array([x for x,y in z],object)[:,None],np.array([y for x,y in z],object)[:,None],np.array([sinc[int(i)] for i in j],object)[:,None]
    def phase_error(M):return M*(tau+se+tau*se)+F(4,G)
    # Pole cell averages from exact interval exp recurrence.
    def exp_pos(x):
        e=sum((x**k/F(factorial(k)) for k in range(100)),F(0))
        return I(e,e+2*x**100/F(factorial(100)))
    assert 0<h/2<1
    ee=1/exp_pos(F(1));step=exp_pos(h/2);gavg=[];ge=F(0)
    for i in range(nc):
        ee2=ee*step;c0=(ee-1/ee)/2;c1=(ee2-1/ee2)/2
        x,er=grid(2*(c1-c0)/h);gavg.append(x);ge=max(ge,er);ee=ee2
    gavg=np.array(gavg,object)[:,None];assert ge<F(1,10**30)
    ny=obj(v['neumann']);ns=int(v['neumann_scale']);tr=obj(v['trig_center']);ts=int(v['trig_scale']);pc=obj(v['pole_coeff']);ps=int(v['pole_scale'])
    rt,re=grid(sqrtint(2));rt0,re0=grid(1/sqrtint(2));sg=np.where((v['ms']//2)%2,-1,1).astype(object)[:,None]
    # Every synthesis coefficient multiplies cos(j*pi*x/8)/2.
    # Neumann zero is 1/2, TN zero is 1/sqrt(8).
    cn=ny*sg*rt//ns;cn[v['ms']==0]=ny[v['ms']==0]*G//ns
    ct=tr*G//ts;ct[v['trig_indices']==0]=tr[v['trig_indices']==0]*rt0//ts
    C=np.vstack([cn,ct]);cerror=max(F(max(abs(int(x)) for x in ny.flat),ns)*re,F(max(abs(int(x)) for x in tr.flat),ts)*re0)+F(1,G)
    Pv=[];Psur=[];Sc=[];pv_point=F(0);sur_point=F(0);coeferr=F(0)
    def synth(j,c,err):
        wr,wi,sc=phase_arrays(j);A=np.zeros((N,c.shape[1]),object);B=A.copy()
        assert len(j)<=N
        np.add.at(A,j%N,c*wr*sc//(G*G));np.add.at(B,j%N,c*wi*sc//(G*G))
        M=F(max(abs(int(x)) for x in c.flat),G)
        es=phase_error(M)+err*(1+tau)*(1+se)
        a,_,ef=fft(A,B)
        z=i64(a[offset:offset+nc]*R//(2*G))
        return z,(ef+N*es)/2+F(1,R)
    # Exact analytic cell-average control at production N, including
    # positive labels above N and 2N, collisions and quadrants.
    cj=np.array([0,2,N+2,2*N+2,N//2+4,3*N+6],np.int64)
    cc=[7,2,-3,4,5,-2]
    for j in cj:register_phase(j)
    cv,ce=synth(cj,np.array(cc,object)[:,None]*G,F(0))
    for i in (0,1,17,nc//4,nc//2,nc-2,nc-1):
        x0=-2+i*h;x1=x0+h;exact=I(0)
        for j,c in zip(cj,cc):
            w=int(j)*pi/8
            exact+=I(F(c,2)) if j==0 else c*(trig(w*x1,1)-trig(w*x0,1))/(2*w*h)
        v0=F(int(cv[i,0]),R)
        assert v0-ce<=F(exact.h,D) and v0+ce>=F(exact.l,D),(i,str(v0),str(ce),repr(exact))
    del cv
    receipt['aliased_cell_integral_control']='PASS';save()
    covered=[]
    for start in range(0,n,2):
        stop=min(start+2,n);sl=slice(start,stop);width=stop-start
        A=np.zeros((N,width),object);B=A.copy()
        covered.extend(range(start,stop))
        A[offset:offset+nc]=obj(U[:,sl])*(G//R)
        ar,ai,ef=fft(A,B)
        wr,wi,sc=phase_arrays(rj)
        # Exact <cos(j*pi*x/8)/2,u> cell integral.
        x=(ar[rj%N]*wr-ai[rj%N]*wi)*sc//(G*G)
        M=F(N*max(abs(int(t)) for t in U[:,sl].flat),R)
        eg=h/2*(ef*(1+tau)*(1+se)+phase_error(M))+F(1,G)
        y=x*h.numerator//(2*h.denominator)
        ww=np.array(aw,object)[:,None];cs=y*ww//(10**8-ww)
        ec=eg*max(F(w,10**8-w) for w in aw)+F(1,G)
        coeferr=max(coeferr,ec)
        pv,ep=synth(jv,C[:,sl],cerror)
        pole=i64(gavg*pc[:,sl]*R//(G*ps))
        ep+=ge*F(max(abs(int(t)) for t in pc[:,sl].flat),ps)+F(1,R)
        pv=i64(obj(pv)+obj(pole))
        su,es=synth(rj,cs,ec)
        Pv.append(pv);Psur.append(su);Sc.append(cs);pv_point=max(pv_point,ep);sur_point=max(sur_point,es)
        print('directed Fourier averages columns',stop,flush=True)
    assert covered==list(range(n))
    PV=np.column_stack(Pv);PS=np.column_stack(Psur);SC=np.column_stack(Sc)
    assert PV.shape==PS.shape==(nc,n) and SC.shape==(len(rj),n)
    ePV=sqrtup(F(4*n))*pv_point;ePS=sqrtup(F(4*n))*sur_point
    Gu=h*rat(gram(U),R*R);nu=sqrtup(rows(Gu))
    # Persist costly Fourier products before shift overlay. Each file
    # is below the single-blob limit and has exact integer contents.
    for name,arr in [('PV',PV),('PS',PS),('SC',np.array(SC,str))]:
        dst=out/f'averages-{name}.npz'
        np.savez_compressed(dst,values=arr,scale=str(G if name=='SC' else R))
    receipt['averages_checkpoint']={'files':{f'averages-{k}.npz':sha((out/f'averages-{k}.npz').read_bytes()) for k in ('PV','PS','SC')},
        'ePV':str(ePV),'ePS':str(ePS),'coefficient_error':str(coeferr)}
    save()
    # Exact shifted step operator on the physical interval:
    # (1+6/5*399/50)u - 6/5 sum kappa (u(x-a)+u(x+a)).
    # Shift breakpoints are rationally enclosed; no midpoint
    # treatment of discontinuities or periodic wrap.
    JUMP=np.vstack([U[:1],U[1:]-U[:-1],-U[-1:]])
    jump=sqrtup(rows(rat(gram(JUMP),R*R)))
    W=10**20
    def shift(k):
        # Values u[i-k] with zero extension.
        a=np.zeros_like(U)
        if 0<=k<nc:a[k:]=U[:nc-k]
        if -nc<k<0:a[:nc+k]=U[-k:]
        return a
    z0=i64(obj(U)*(1+F(6,5)*F(399,50)).numerator//(1+F(6,5)*F(399,50)).denominator)
    # One output-grid floor in each term, L2 Frobenius bound.
    ez=sqrtup(F(4*n))/R
    shifts=[]
    pp={}
    for p in range(2,55):
        if all(p%q for q in range(2,isqrt(p)+1)):
            k=p
            while k<=54:pp[k]=p;k*=p
    assert len(pp)==24
    for prime_power,p in pp.items():
        weight=-F(6,5)*logi(I(p))/sqrtint(prime_power)
        w,ew=grid(weight,W)
        for s in (-1,1):
            v0=s*logi(I(prime_power))/h
            k=v0.l//D;assert v0.h//D==k
            th,eth=grid(v0-k,W);assert 0<=th<=W
            left=i64(obj(shift(k+1))*w//W)
            z0=i64(obj(z0)+obj(left))
            shifts.append((th,k,w))
            ez+=ew*nu+(abs(F(w,W))+ew)*sqrtup(h*eth)*jump+sqrtup(F(4*n))/R
    shifts.sort()
    def advance(z,k,w):
        l=i64(obj(shift(k+1))*w//W);r=i64(obj(shift(k))*w//W)
        return i64(obj(z)+obj(r)-obj(l))
    z=z0.copy();last=0;acc=np.zeros(U.shape,object)
    for th,k,w in shifts:
        acc+=obj(z)*(th-last);z=advance(z,k,w);last=th
    acc+=obj(z)*(W-last)
    Zbar=i64(acc//W);del acc
    eZbar=ez+sqrtup(F(4*n))/R
    # Integrate all 49 constant subcell pieces exactly, using
    # the rounded mean only as an arbitrary constant comparison.
    z=z0.copy();last=0;gz=np.zeros((n,n),object)
    for th,k,w in shifts+[(W,0,0)]:
        if th>last:
            zz=i64(obj(z)-obj(Zbar));gz+=gram(zz)*(th-last)
        if w:z=advance(z,k,w)
        last=th
    Gz=h*rat(gz,W*R*R);Gz=inflate(Gz,ez)
    print('exact shift overlay complete',float(rows(Gz)),flush=True)
    # Smooth part s=v-surplus. Bound its within-cell deviation
    # by cell Poincare, h/pi < h/3, and the derivative Gram on
    # the full 16-period circle. Include exact pole derivative.
    rawC=np.vstack([C,-SC]);rawj=np.r_[jv,rj]
    jfull,invj,counts=np.unique(rawj,return_inverse=True,return_counts=True)
    Cfull=np.zeros((len(jfull),n),object);np.add.at(Cfull,invj,rawC)
    assert sum(counts)==len(rawj)
    # The common cosine coefficients must be added before squaring.
    # Bound summed coefficient errors by multiplicity at each label.
    merge_error=int(max(counts))*max(cerror,coeferr)
    deriv=i64(Cfull*jfull[:,None]*R//G)
    Gd=2*F(22,56)**2*rat(gram(deriv),R*R)
    # Conversion and original coefficient enclosure: full double
    # circle sine/cosine norm sqrt(2), max frequency j*pi/8.
    ed=sqrtup(F(2*deriv.size))*F(22,56)*(F(1,R)+int(max(jfull))*merge_error)
    Gd=inflate(Gd,ed)
    # ||(cosh(x/2))'||_L2(I) < 2.
    Gp=4*rat(pc.T@pc,ps*ps)
    Gs=(h/3)**2*young(Gd,Gp)
    # Orthogonal cell means and within-cell error. No assumption
    # that the sampled FFT residual bounds the continuous residual.
    PR=i64(obj(PV)-obj(PS)-obj(Zbar));ePR=ePV+ePS+eZbar
    Gr=inflate(h*rat(gram(PR),R*R),ePR)+young(Gz,Gs)
    assert np.array_equal(Gr,Gr.T)
    # Save directed residual and shift means before terminal algebra.
    dst=out/'residual-checkpoint.npz'
    np.savez_compressed(dst,Gu=np.array(Gu,str),Gz=np.array(Gz,str),Gs=np.array(Gs,str),Gr=np.array(Gr,str),
        Zbar=Zbar,scale=str(R),ePV=str(ePV),ePS=str(ePS),eZbar=str(eZbar),nu=str(nu),cell_width=str(h))
    receipt['residual_checkpoint_sha256']=sha(dst.read_bytes())
    receipt['continuous']={'cell_count':nc,'cell_width':str(h),'fourier_size':N,'shift_breakpoints':len(shifts),'mean_residual_norm_upper':float(sqrtup(rows(inflate(h*rat(gram(PR),R*R),ePR)))),'shift_variance_norm_squared_upper':float(rows(Gz)),'smooth_variance_norm_squared_upper':float(rows(Gs)),'continuous_residual_gram_norm_upper':float(rows(Gr)),'projection_errors':{'v':str(ePV),'surplus':str(ePS),'shift':str(eZbar)},'exact_shift_overlay':'PASS','integer_fft':'PASS','alias_handling':'exact original frequency phase and sinc; modulo N DFT bins; additive collisions'}
    save()
    # M>=I inherited; for r=v-Mu,
    # v*M^-1 v <= 2 sym(v*u)-u*Mu+r*r,
    # ||M^-1v||^2 <= (1+t)u*u+(1+1/t)r*r.
    # Representation transport uses the existing weighted D.
    cross=h*rat(gram(U,PV),R*R);mc=h*rat(gram(U,i64(obj(PS)+obj(Zbar))),R*R)
    Fup=2*sym(cross)-sym(mc)+nu*(2*ePV+ePS+eZbar)*np.eye(n,dtype=object)
    # No terminal LDL or coordinate receipt assertion in this producer.
    # Durable exact input for independently executable terminal stage.
    dst=out/'assembly-checkpoint.npz'
    np.savez_compressed(dst,Gu=np.array(Gu,str),Gz=np.array(Gz,str),Gs=np.array(Gs,str),Gr=np.array(Gr,str),
        cross=np.array(cross,str),mc=np.array(mc,str),Fup=np.array(Fup,str),
        ePV=str(ePV),ePS=str(ePS),eZbar=str(eZbar),nu=str(nu),Q_gram_defect=str(qdef))
    receipt['assembly_checkpoint_sha256']=sha(dst.read_bytes())
    receipt['frequency_merge']={'raw_rows':len(rawj),'unique_rows':len(jfull),'max_multiplicity':int(max(counts)),'zero_mode_count':int(sum(rawj==0))};receipt['status']='PASS_PRODUCER';save()
    print('PASS_PRODUCER exact continuous checkpoint',receipt['assembly_checkpoint_sha256'],flush=True)
except Exception as e:
    receipt['error']=repr(e);receipt['traceback']=traceback.format_exc();save();raise

# R5.1 acceptance: no replacement trial or allowance. Match all original arrays.
try:
    old=P('historical-evidence/custody/w02-int/r428-even-refined-continuous')
    raw=read(old/'result.json','74176468927cbbb82d71820572cf859267ded08a',True)
    hist=json.loads(raw);assert hist['status']=='PASS_PRODUCER' and receipt['status']=='PASS_PRODUCER'
    assert hist['receiver_evidence']==receipt['receiver_evidence'] and hist['refined_evidence']==receipt['refined_evidence']
    assert hist['coordinates_sha256']==receipt['coordinates_sha256'] and hist['sampled_proposal']['response_sha256']==receipt['sampled_proposal']['response_sha256']
    files=dict(hist['averages_checkpoint']['files'])
    files.update({'residual-checkpoint.npz':hist['residual_checkpoint_sha256'],'assembly-checkpoint.npz':hist['assembly_checkpoint_sha256']})
    for name,digest in files.items():
        old_raw=read(old/name,digest);new_raw=(out/name).read_bytes()
        a,b=npz(old_raw),npz(new_raw)
        assert set(a)==set(b),(name,'fields')
        for key in a:
            assert a[key].dtype==b[key].dtype and a[key].shape==b[key].shape and np.array_equal(a[key],b[key]),(name,key)
        receipt.setdefault('literal_checkpoints',[]).append({'file':name,'original_sha256':digest,'regenerated_sha256':sha(new_raw),'fields':sorted(a),'literal_match':True});save()
    assert len(receipt['literal_checkpoints'])==5 and len(receipt['CRT_grams'])>=8
    receipt.update(status='PASS_LITERAL_CONTINUOUS_INTEGER_REPLAY',promotion='NO_NEW_RANK_CLAIM',standing_conditional_index=202,scope='even continuous producer regeneration using integer-only Gram products; original scalar and analytic integration inequalities reused',limitations=['Not independent derivation or Lean proof of the FFT/shift/derivative enclosures','Historical complement exact-dot model remains separate','Odd continuous producer not replayed here'])
    save();print(receipt['status'],flush=True)
except Exception as e:
    receipt.update(status='FAILED_LITERAL_COMPARISON',error=repr(e),traceback=traceback.format_exc());save();raise
