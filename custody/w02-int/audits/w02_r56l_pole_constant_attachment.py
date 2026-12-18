"""R5.6l independent pole and constant enclosure, all vector coordinates.
All interval operations use mathematical integers. No AX import or dense solve.
"""
import hashlib,io,json,sys,subprocess,tempfile,zipfile,shutil
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,factorial
from functools import lru_cache
import numpy as np
base=Path('custody/w02-int');out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','scope':'independent literal pole and constant enclosure under stated physical model','promotion':'WITHHELD','standing_conditional_index':202,'parities':{}}
D=10**18;S=2**26;W=10**8;R=8192
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def ceil(a,b):return -((-a)//b)
def cv(x):
    t=F(x)*D;return t.numerator//t.denominator,ceil(t.numerator,t.denominator)
def bracket(lo,hi):return cv(lo)[0],cv(hi)[1]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    v=[x*y for x in a for y in b];return min(v)//D,ceil(max(v),D)
def div(a,b):
    assert b[0]>0
    return min(x*D//y for x in a for y in b),max(ceil(x*D,y) for x in a for y in b)
def scale(a,x):return mul(a,cv(x))
def sqrt(a):
    assert a[0]>=0
    return isqrt(a[0]*D),isqrt(a[1]*D)+1
def logsmall(q):
    z=(q-1)/(q+1);v=sum((2*z**(2*j+1)/(2*j+1) for j in range(45)),F(0))
    return v,v+2*z**91/(91*(1-z*z))
@lru_cache(None)
def logn(n):
    k=n.bit_length()-1;a,b=logsmall(F(n,2**k));c,d=logsmall(F(2));return a+k*c,b+k*d
def atan(x,N):
    s=sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(N)),F(0))
    t=s+(-1)**N*x**(2*N+1)/(2*N+1);return min(s,t),max(s,t)
al,ah=atan(F(1,5),40);bl,bh=atan(F(1,239),16)
pil,pih=16*al-4*bh,16*ah-4*bl;pi=bracket(pil,pih)
assert F(3)<pil<pih<F(22,7)
@lru_cache(None)
def expq(x):
    assert abs(x)<=2
    if x<0:
        a,b=expq(-x);return 1/b,1/a
    s=sum((x**k/factorial(k) for k in range(41)),F(0));t=x**41/factorial(41)
    return s,s+t/(1-x/42)
def expi(a):return bracket(expq(F(a[0],D))[0],expq(F(a[1],D))[1])
def seed(n,m):
    a,b=logn(n);a*=F(m,8);b*=F(m,8);k=((a+b)/2+1)//2;a-=2*k;b-=2*k
    vals=[x*y for x in (a,b) for y in (pil,pih)];lo,hi=min(vals),max(vals);mid=(lo+hi)/2
    z=F(mid*10**24//1,10**24);rad=max(abs(z-lo),abs(hi-z))
    assert abs(z)<4
    v=[]
    for odd in (0,1):
        poly=sum(((-1)**j*z**(2*j+odd)/factorial(2*j+odd) for j in range(24)),F(0))
        t=int((poly*D+F(1,2))//1)
        assert abs(F(t,D)-poly)+abs(z)**(48+odd)/factorial(48+odd)+rad<F(1,D)
        v.append(t)
    return v
def table(n,m,k):
    a,b=seed(n,m);x,y=D,0;v=[]
    for i in range(k):
        v.append((x,y));x,y=(x*a-y*b)//D,(x*b+y*a)//D
    return v
def phases(n,ids):
    assert 0<=min(ids)<=max(ids)<R*R
    lo=table(n,1,R);hi=table(n,R,max(ids)//R+1)
    out={}
    for j in ids:
        a,b=lo[j%R];c,d=hi[j//R]
        x,y=(a*c-b*d)//D,(a*d+b*c)//D
        out[j]=((x-131075,x+131075),(y-131075,y+131075))
    return out
assert F(16*R+2,D)+F(8*R,D)**2<F(131075,D) and 16*R<=4*D
O=cv(1);zero=cv(0);h=sqrt(cv(F(1,2)))
octants=[(O,zero),(h,h),(zero,O),(neg(h),h),(neg(O),zero),(neg(h),neg(h)),(zero,neg(O)),(h,neg(h))]
pp={}
for p in range(2,55):
    if all(p%d for d in range(2,isqrt(p)+1)):
        n=p
        while n<=54:pp[n]=p;n*=p
assert len(pp)==24
def omega(j):return scale(pi,F(j,8))
def eprim(om,co,si,ax,ex,p):
    den=add(cv(F(1,4)),mul(om,om))
    num=add(scale(co,ax),mul(om,si)) if not p else sub(scale(si,ax),mul(om,co))
    return div(mul(ex,num),den)
def primitive(om,co,si,ex,em,p,kind):
    if kind=='const':return div(si,om)
    a=eprim(om,co,si,F(1,2),ex,p);b=eprim(om,co,si,F(-1,2),em,p)
    return scale(sub(a,b) if p else add(a,b),F(1,2))
Eplus,Eminus=expi(cv(1)),expi(cv(-1))
def full(j,p,kind):
    co,si=octants[j%8];return primitive(omega(j),co,si,Eplus,Eminus,p,kind)
def arc(name,pin,tmp):
    path=Path(tmp)/name;parts=sorted((Path('custody/T1D-archives/parts')/name).glob('part-*.bin'));assert parts
    with path.open('wb') as f:
        for part in parts:
            with part.open('rb') as g:shutil.copyfileobj(g,f)
    with path.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==pin
    return zipfile.ZipFile(path)
def get(c,p):
    if subprocess.run(['git','cat-file','-e',c+'^{commit}'],capture_output=True).returncode:
        subprocess.run(['git','fetch','--no-tags','--depth=1','origin',c],check=True)
    return subprocess.check_output(['git','show',c+':'+str(p)])
def vectorcheck(vals,archive,key):
    a=archive[key];assert a.dtype==np.int64 and a.shape==(len(vals),)
    e=F(str(archive[key+'err']));assert e>=0
    ds=[max(abs(S*l-D*int(x)),abs(S*h-D*int(x))) for (l,h),x in zip(vals,a)]
    ss=sum(x*x for x in ds);assert ss<=(S*D*e)**2,(key,str(F(isqrt(ss)+1,S*D)),str(e))
    return {'entries':len(vals),'independent_L2_upper':str(F(isqrt(ss)+1,S*D)),'archived_error':str(e)}
def scalarcheck(a,archive,key):
    lo,hi=F(str(archive[key+'lo'])),F(str(archive[key+'hi']))
    assert lo<=F(a[0],D)<=F(a[1],D)<=hi,(key,a,str(lo),str(hi))
    return [str(lo),str(hi)]
save()
try:
    parent=(base/'r56k-source-array-attachment/result.json').read_bytes()
    assert blob(parent)=='5d5cea8c568418922c3b6feb10ec0a19cd75045c'
    prev=json.loads(parent);assert prev['status']=='PASS_CONDITIONAL_SOURCE_ARRAY_REPLAY_AND_PARTITION'
    inputs={}
    for n,pin in prev['literal_input_sha256'].items():
        b=(base/'r56k-source-array-attachment'/n).read_bytes();assert sha(b)==pin
        with np.load(io.BytesIO(b),allow_pickle=False) as f:inputs[n]={k:f[k] for k in f.files}
    low=list(map(int,inputs['aw_low_bounds.npz']['d']));aq=inputs['aq_deficits.npz'];as_=inputs['as_surplus.npz']
    with tempfile.TemporaryDirectory() as tmp,arc('CR-INT-T1D-BK-reproducibility.zip','805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac',tmp) as bk:
        for p,par,c,pin,ridge,carrierpin,bipin in [
            (0,'even','dc35fe371588cbd9e888291f87e98caac7329449','31a7a80100eb71270858f85a5bf7428b6a8cb698',1024,'645bcc1e1c35fe2caadd79f96c31fac77f7c75347b7079e72092f4e8eecc4460','649b2ff7d909fa85bb3319489a25d236fb9285fb9c08f42e0f8240ff0e0291e9'),
            (1,'odd','d16f4e8205e624c67b08996a13be08c23b95b376','93325c11be252fc0e7e1beb16e93d26ef4a59854',512,'91eea5e3a1f72e22fab80b6a4fee8ec5d64fb6696c50df4b1e052345c2264f3c','184ea2bf757fd6f85958ac5e8df296c207cf73115e65bb91d6de9686852a8d7c')]:
            r['status']='RUNNING_'+par;save()
            with arc(f'CR-INT-T1D-BI-{par}-projected-checkpoint.zip',bipin,tmp) as bi:
                b=bi.read('az_carr.npy');assert sha(b)==carrierpin
                ids=list(map(int,np.load(io.BytesIO(b),allow_pickle=False)))
            assert len(ids)==len(set(ids))==960 and all(j>0 and j%2==p for j in ids)
            lj=[j for j in range(2-p,1024,2) if 2*low[j]<W];lk=[j for j in range(2-p,1024,2) if 2*low[j]>W]
            js=lj+list(map(int,aq[f'j{p}']));ks=lk+list(map(int,as_[f'j{p}']))
            ws=[W-2*low[j] for j in lj]+list(map(int,aq[f'b{p}']))
            aa=[(2*low[j]-W)*W//(2*low[j]) for j in lk]+list(map(int,as_[f'a{p}']))
            assert len(js)==len(ws)==prev['parities'][par]['deficit'] and len(ks)==len(aa)==prev['parities'][par]['surplus']
            b=bk.read(par+'/pole.npz');a=np.load(io.BytesIO(b),allow_pickle=False)
            q={'archive_pole_sha256':sha(b),'carrier_sha256':carrierpin,'vectors':{},'scalar_intervals':{}}
            r['parities'][par]=q
            phase={n:phases(n,ids) for n in pp}
            for kind in ('pole','const') if p==0 else ('pole',):
                q['vectors'][kind+'T']=vectorcheck([mul(full(j,p,kind),sqrt(cv(F(w,W)))) for j,w in zip(js,ws)],a,kind+'T')
                q['vectors'][kind+'R']=vectorcheck([mul(full(j,p,kind),sqrt(cv(F(w,W)))) for j,w in zip(ks,aa)],a,kind+'R')
                vals=[scale(full(j,p,kind),F(399,200)) for j in ids]
                for n,prime in pp.items():
                    s=bracket(*logn(n));xx=sub(cv(1),scale(s,F(1,2)));ep,em=expi(xx),expi(neg(xx))
                    kap=div(bracket(*logn(prime)),sqrt(cv(n)))
                    for i,j in enumerate(ids):
                        co,si=octants[j%8];cs,sn=phase[n][j]
                        lc=add(mul(co,cs),mul(si,sn));ls=sub(mul(co,sn),mul(si,cs));om=omega(j)
                        upper=primitive(om,co,si,ep,em,p,kind)
                        lower=primitive(om,lc,ls,Eminus,Eplus,p,kind)
                        vals[i]=sub(vals[i],scale(mul(kap,sub(upper,lower)),F(1,4)))
                q['vectors'][kind+'P']=vectorcheck(vals,a,kind+'P');save()
            sinh2=scale(sub(expi(cv(2)),expi(cv(-2))),F(1,2))
            norm=sub(sinh2,cv(2)) if p else add(cv(2),sinh2)
            q['scalar_intervals']['gnorm']=scalarcheck(norm,a,'gnorm')
            if not p:
                b0=F(prev['even_constant']['normalized_deficit']);assert b0==1-2*F(low[0],W)==F(str(a['b0']))
                a0=sqrt(cv(b0/8));s0=scale(mul(a0,scale(sub(Eplus,Eminus),F(1,2))),4)
                q['scalar_intervals']['a0']=scalarcheck(a0,a,'a0');q['scalar_intervals']['s0']=scalarcheck(s0,a,'s0')
            path=base/'r56g-guarded-comparator'/par
            rec=get(c,path/'result.json');assert blob(rec)==pin;rec=json.loads(rec)
            name=f'pole_correction_{ridge}.npz';raw=get(c,path/name);assert sha(raw)==rec['output_hashes'][name]
            with np.load(io.BytesIO(raw),allow_pickle=False) as f:
                pg=f['pg'];assert pg.dtype==np.int64 and pg.shape==(len(js)+(1-p),)
                eg,coef,pe=map(lambda k:F(str(f[k])),('eg','coef','pe'))
                glo,ghi=F(str(a['gnormlo'])),F(str(a['gnormhi']))
                assert coef==F(int(S/ghi),S) and 0<=coef<=1/ghi and eg>=0
                ss=sum(int(x)**2 for x in pg);v=F(isqrt(ss)+(isqrt(ss)**2<ss),S)
                assert pe==coef*(2*v*eg+eg**2)+(1/glo-coef)*(v+eg)**2+F(2*len(pg),S)
                if not p:
                    assert int(pg[-1])==int(F(str(a['s0lo']))*S)
                    assert int(f['const_diag'])==int(b0*S/2)
                q['retained_projection']={'sha256':sha(raw),'pg_norm_upper':str(v),'coef':str(coef),'eg_inherited':str(eg),'pe_recomposed':str(pe),'standing':'PASS_SCALAR_RECOMPOSITION'}
            a.close();save()
    r['status']='PASS_INDEPENDENT_POLE_CONSTANT_VECTOR_ENCLOSURES'
    r['remaining']=['physical source normalization and outer lift/action chain','independent dense trial-action error and norm attachment','remaining dynamic and original BB metric lineage','later exceptional reduction 240 to 202 and Lean']
    save()
except Exception as e:r.update(status='FAILED',error=repr(e));save();raise
