"""R5.3a: original R4.36 physical Gram audit with checked integer contractions, frozen original basis and exact literal output comparison. Original source blob d510388446c67a379673d42388299c2564e469fa."""
"""R4.36 independent physical constraint Gram enclosure on literal BK N.
Reconstruct M from historical directed overlap kernel; derive constant and
Mellin-pole pairings independently by rational interval arithmetic.
No original lift/action or full source admission.
"""
import hashlib,json,os,sys,subprocess,zipfile,tempfile,shutil,re
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,factorial
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]).resolve();name=sys.argv[2];p=int(name=='odd')
assert name in ('even','odd');out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','parity':name,'scope':'direct physical constraint Gram enclosure for literal BK basis; checked integer-only physical contractions; inherited directed overlap kernel','promotion':'WITHHELD'}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(f):
    with Path(f).open('rb') as x:return hashlib.file_digest(x,'sha256').hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def ceil(x):return -((-x.numerator)//x.denominator)
def rt(x):return isqrt(x)+(isqrt(x)**2<x)
def rows(A):return max(sum(abs(int(v)) for v in row) for row in A)
def bareiss(A):
    B=A.astype(object).tolist();prev=1
    for k in range(len(B)):
        pivot=int(B[k][k]);assert pivot>0,k
        for i in range(k+1,len(B)):
            for j in range(i,len(B)):
                z=B[i][j]*pivot-B[i][k]*B[k][j]
                v,rem=divmod(z,prev);assert rem==0;B[i][j]=B[j][i]=v
        prev=pivot
    return len(B)
# Directed rational interval: endpoints rounded on 10^30 grid.
P=10**30
class I:
    def __init__(self,a,b=None):
        a,b=F(a),F(a if b is None else b)
        self.lo=F(a*P//1,P);self.hi=F(ceil(b*P),P);assert self.lo<=self.hi
    def __add__(self,b):
        b=iv(b);return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,b):return self+-iv(b)
    def __rsub__(self,b):return iv(b)+-self
    def __mul__(self,b):
        b=iv(b);v=[a*c for a in (self.lo,self.hi) for c in (b.lo,b.hi)]
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=iv(b);assert b.lo*b.hi>0
        return self*I(1/b.hi,1/b.lo)
def iv(x):return x if isinstance(x,I) else I(x)
def sqrt(x):
    x=iv(x);assert x.lo>=0
    a=isqrt(int(x.lo*P*P));b=isqrt(int(x.hi*P*P))+1
    return I(F(a,P),F(b,P))
def atan(x):
    s=sum(((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(60)),F(0))
    e=x**121/121
    return I(s-e,s+e)
pi=16*atan(F(1,5))-4*atan(F(1,239))
# exp(1) positive series, geometric bound for remainder.
e=sum((F(1,factorial(k)) for k in range(60)),F(0))
ex=I(e,e+F(61,60*factorial(60)))
exi=I(1)/ex;sh=(ex-exi)/2;ch=(ex+exi)/2;sh2=(ex*ex-exi*exi)/2
sq2=sqrt(2)/2
def trig(j):
    return [(I(1),I(0)),(sq2,sq2),(I(0),I(1)),(-sq2,sq2),(I(-1),I(0)),(-sq2,-sq2),(I(0),I(-1)),(sq2,-sq2)][j%8]
def grid(a,S):
    c=int((a.lo+a.hi)*S//2);return c,max(abs(F(c,S)-a.lo),abs(F(c,S)-a.hi))
DOT_AUDIT=[]
def prime(k):
    return k>1 and all(k%d for d in range(2,isqrt(k)+1))
def dot(A,B):
    """Checked signed integer product. CRT handles intermediate cancellation
    even when the absolute product sum exceeds signed 64-bit range."""
    import time
    t0=time.monotonic()
    assert A.dtype==B.dtype==np.int64 and A.ndim==B.ndim==2
    n=A.shape[1];assert n==B.shape[0] and n>0
    ma=max(abs(int(A.min())),abs(int(A.max())))
    mb=max(abs(int(B.min())),abs(int(B.max())))
    bound=n*ma*mb
    if bound<2**63:
        R=np.ascontiguousarray(A)@np.asfortranarray(B)
        assert R.dtype==np.int64
        primes=[];modulus=0
    else:
        primes=[];modulus=1;q=2**20+1
        while modulus<=2*bound:
            while not prime(q):q+=2
            assert q<2**21 and n*(q-1)**2<2**63
            primes.append(q);modulus*=q;q+=2
        R=np.empty((A.shape[0],B.shape[1]),dtype=np.int64)
        residues=[np.asfortranarray(B%q) for q in primes]
        for lo in range(0,A.shape[0],128):
            aa=A[lo:lo+128]
            C=np.zeros((len(aa),B.shape[1]),dtype=object);M=1
            for q,bb in zip(primes,residues):
                z=(np.ascontiguousarray(aa%q)@bb)%q
                assert z.dtype==np.int64
                C+=M*((z.astype(object)-C)*pow(M,-1,q)%q);M*=q
            assert M==modulus
            C=np.where(C>M//2,C-M,C)
            assert -2**63<=int(C.min())<=int(C.max())<2**63
            assert max(abs(int(C.min())),abs(int(C.max())))<=bound
            R[lo:lo+len(aa)]=C.astype(np.int64)
    probes={(i,j) for i in {0,len(A)//2,len(A)-1} for j in {0,B.shape[1]//2,B.shape[1]-1}}
    for i,j in probes:
        assert int(R[i,j])==sum(int(x)*int(y) for x,y in zip(A[i],B[:,j]))
    maximum=max(abs(int(R.min())),abs(int(R.max())))
    assert maximum<=bound
    DOT_AUDIT.append({'shape':[list(A.shape),list(B.shape)],'method':'int64 CRT' if primes else 'direct int64','absolute_bound':str(bound),'moduli':primes,'modulus_product':str(modulus),'maximum_result':str(maximum),'independent_integer_probes':len(probes),'elapsed_seconds_diagnostic':time.monotonic()-t0})
    print('exact integer dot',A.shape,B.shape,'primes',len(primes),flush=True)
    return R
def dot_control():
    A=np.array([[2**40,2**40,-2**40,-2**40],[-2**40,2**40,2**40,-2**40]],dtype=np.int64)
    B=np.array([[2**30,2**30],[2**30,2**30],[2**30,2**30],[2**30,2**30-1]],dtype=np.int64)
    assert A.shape[1]*int(abs(A).max())*int(abs(B).max())>2**63
    assert np.array_equal(dot(A,B),A.astype(object)@B.astype(object))
    assert np.array_equal(dot(A,B),np.array([[0,2**40],[0,2**40]],dtype=np.int64))
    return 'PASS'

save()
try:
    r['overflow_cancellation_control']=dot_control();r['dot_audit']=DOT_AUDIT;save()
    arc=root/'custody/T1D-archives/parts'
    rec=(root/'reconstruction-evidence/custody/w02-int/r435-bk-reconstruction'/name/'result.json').read_bytes()
    assert blob(rec)==('8af68dcbca9c768a98c82557f1e341e9f42ba9e7' if p else 'eeb2392608cd7a9f165483f58ba6f1790f39f8a6')
    rr=json.loads(rec);assert rr['status']=='PASS_FROZEN_COMPLEMENT_REPLAY'
    with tempfile.TemporaryDirectory() as t:
        work=Path(t);st='BA' if p else 'BD';pin='82b22301416f6c99c6682a1b8f5cb3d6ff7ab3bd' if p else '9338ddf46e24310e257190b6ea0ffa09fe9c8805'
        ps=sorted((arc/f'CR-INT-T1D-{st}-reproducibility.zip').glob('part-*.bin'));assert len(ps)==1 and blob(ps[0].read_bytes())==pin
        with zipfile.ZipFile(ps[0]) as z:
            for x in z.infolist():
                if not x.is_dir() and Path(x.filename).name==x.filename:(work/x.filename).write_bytes(z.read(x))
        raw=b''.join(x.read_bytes() for x in sorted((arc/'CR-INT-T1D-BK-reproducibility.zip').glob('part-*.bin')))
        assert hashlib.sha256(raw).hexdigest()=='805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac'
        import io
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            for n in ('exceptional.npz','physical_dictionary.npz','physical_gram.npz'):(work/n).write_bytes(z.read(name+'/'+n))
        code=(work/'az_prepare.py').read_text()
        code,n=re.subn(r"^for label,xx,yy,rr,ss,diag in .*:$","for label,xx,yy,rr,ss,diag in [('M',j,j,r,r,None)]:",code,flags=re.M)
        assert n==1
        (work/'r436_gram_prepare.py').write_text(code);shutil.copyfile(work/'r436_gram_prepare.py',out/'r436_gram_prepare.py')
        env=os.environ.copy();env.update(OPENBLAS_NUM_THREADS='4',NUMBA_NUM_THREADS='4',PYTHONUNBUFFERED='1')
        r['status']='REGENERATING_PHYSICAL_M';save()
        with (out/'gram-prepare.log').open('w') as f:
            proc=subprocess.Popen([sys.executable,'r436_gram_prepare.py'],cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1)
            for line in proc.stdout:print(line,end='',flush=True);f.write(line);f.flush()
            assert proc.wait()==0
        assert sha(work/'az_M.npy')==rr['grid_hashes']['az_M.npy']
        M=np.load(work/'az_M.npy').astype(np.int64);em=F((work/'az_M.err').read_text())
        with np.load(work/'exceptional.npz') as a,np.load(work/'physical_dictionary.npz') as dic:
            N=a['E'].astype(np.int64);Q=int(a['scale']);dE=F(str(a['dE']));j=dic['indices'];w=dic['weights'];W=int(dic['weight_scale'])
        S=2**26;m,d=N.shape;assert (m,d)==((5143,119) if p else (5081,121))
        assert Q==2**23 and W==10**8 and 0<=dE<1
        assert m*int(np.max(np.abs(N)))**2+Q*Q<2**63
        assert rows(dot(N.T,N)-Q*Q*np.eye(d,dtype=np.int64))<=dE*Q*Q
        assert M.shape==((m,m) if p else (m-1,m-1)) and np.array_equal(M,M.T)
        # Independent constant overlap, not BJ's residual constant.
        if not p:
            assert j[-1]==0 and not np.any(j[:-1]==0)
            v=[];ev=[]
            b0=sqrt(F(int(w[-1]),8*W))
            for jj,ww in zip(j[:-1],w[:-1]):
                jj=int(jj);omega=pi*jj/8;_,sn=trig(jj)
                c,e=grid(b0*sqrt(F(int(ww),W))*sn/omega,S);v.append(c);ev.append(e)
            c,e=grid(I(F(int(w[-1]),2*W)),S)
            aug=np.empty((m,m),dtype=np.int64);aug[:-1,:-1]=M;aug[-1,:-1]=aug[:-1,-1]=v;aug[-1,-1]=c;M=aug
            em+=rt(m)*max(ev)+e
        # Exact products then directed floor. Two errors: rectangular and square.
        first=dot(M,N)//Q
        r['status']='FIRST_EXACT_CONTRACTION_PASS';save()
        center=dot(N.T,first)//Q
        r['status']='SECOND_EXACT_CONTRACTION_PASS';save()
        center=(center+center.T)//2
        ec=(1+dE)*em+(1+dE)*F(rt(m*d),S)+F(2*d,S)
        v=[];ev=[]
        for jj,ww in zip(j,w):
            jj=int(jj);b=sqrt(F(int(ww),W));omega=pi*jj/8
            if jj==0:
                assert not p
                a=4*b*sh/sqrt(8)
            else:
                co,sn=trig(jj)
                a=b*((ch*sn/2-omega*sh*co) if p else (sh*co/2+omega*ch*sn))/(I(F(1,4))+omega*omega)
            c,e=grid(a,S);v.append(c);ev.append(e)
        v=np.array(v,dtype=np.int64);ve=rt(m)*max(ev)
        pv=dot(N.T,v[:,None]).ravel()//Q
        pe=(1+dE)*ve+F(rt(d),S)
        norm=F(rt(sum(int(x)**2 for x in pv)),S)
        gnorm=sh2-2 if p else sh2+2
        assert gnorm.lo>0
        inv=I(1)/gnorm;coef=(inv.lo+inv.hi)/2;coeferr=(inv.hi-inv.lo)/2
        radius=ec+coef*(2*norm*pe+pe*pe)+coeferr*(norm+pe)**2+F(d,S)
        # Exact rational pole subtraction on the small compressed matrix.
        K=center.astype(object)
        for i in range(d):
            for k in range(i,d):K[i,k]=K[k,i]=int(K[i,k])-(coef*int(pv[i])*int(pv[k])/S//1)
        gl=F(187 if p else 177,100)
        lower=K-ceil((gl+radius)*S)*np.eye(d,dtype=object)
        upper=int((F(12)-radius)*S//1)*np.eye(d,dtype=object)-K
        lp=bareiss(lower);up=bareiss(upper)
        assert max(abs(int(x)) for x in K.ravel())<2**63
        np.savez_compressed(out/'physical-gram.npz',K=K.astype(np.int64),scale=S,error=str(radius),pole_vector=pv,pole_error=str(pe),physical_overlap_radius=str(em),compressed_radius=str(ec))
        r.update(status='PASS_RECONSTRUCTED_PHYSICAL_GRAM',dimension=d,physical_M_sha256=sha(work/'az_M.npy'),gram_lower=str(gl),gram_upper='12',lower_pivots=lp,upper_pivots=up,gram_radius=str(radius),gram_radius_diagnostic=float(radius),pole_error=str(pe),output_sha256=sha(out/'physical-gram.npz'),remaining=['original normalized lift/corrector and directed action/tail chain','source/form-domain analytical review'])
        old=root/'historical-gram-evidence/custody/w02-int/r436-physical-gram'/name
        raw=(old/'result.json').read_bytes()
        assert blob(raw)==('c729f01f6cc048ca7fd57aebc99accd20386a35e' if p else 'c338d53dbaef33644bee343703d9b86dcee486c1')
        oldrec=json.loads(raw);assert oldrec['status']=='PASS_RECONSTRUCTED_PHYSICAL_GRAM'
        assert sha(old/'physical-gram.npz')==oldrec['output_sha256']
        with np.load(old/'physical-gram.npz',allow_pickle=False) as a,np.load(out/'physical-gram.npz',allow_pickle=False) as b:
            assert set(a.files)==set(b.files)
            for k in a.files:
                assert a[k].dtype==b[k].dtype and a[k].shape==b[k].shape and np.array_equal(a[k],b[k]),k
        assert r['gram_radius']==oldrec['gram_radius'] and r['physical_M_sha256']==oldrec['physical_M_sha256']
        r.update(status='PASS_LITERAL_PHYSICAL_GRAM_INTEGER_REPLAY',promotion='NO_NEW_RANK_CLAIM',standing_conditional_index=202,original_output_sha256=oldrec['output_sha256'],literal_fields=True,remaining=['large complement comparator dot products','archive overlap kernel arithmetic audit','independent analytical and Lean certification'])
        save();print(json.dumps(r,indent=2),flush=True)
except Exception as exc:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
