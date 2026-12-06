"""R4.37 direct rank of literal trial synthesis modulo frozen BK complement.

Authenticate actual BO/merged/kernel coefficient centers and their error
radii used by the signed energy chain. Reconstruct weighted physical
overlaps with pole-null Neumann primitives. Prove injectivity using a
rational left-inverse residual. Does not regenerate coefficient radii,
action/tail bounds or the original signed source identity.
"""
import hashlib,io,json,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]).resolve();name=sys.argv[2];p=int(name=='odd')
assert name in ('even','odd');out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','parity':name,'scope':'direct constraint quotient rank conditional on authenticated synthesis coefficient radii','promotion':'WITHHELD'}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p,h,git=False):
    b=p.read_bytes();assert (blob(b) if git else sha(b))==h,p;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def obj(a):return np.vectorize(int,otypes=[object])(a)
def strs(a):return np.array(a,dtype=str)
def rt(x):return isqrt(x)+(isqrt(x)**2<x)
def norm(a,s=1):return F(rt(sum(int(v)**2 for v in a.flat)),s)
def op(a,s=1):
    g=a.T@a
    return sqrtup(F(max(sum(abs(int(x)) for x in row) for row in g),s*s))
def sqrtup(v,S=10**80):
    assert v>=0
    a=isqrt(v.numerator*S*S//v.denominator)
    return F(a+(F(a*a,S*S)<v),S)
def dyadic(a):
    assert np.all(np.isfinite(a))
    z=[float(x).as_integer_ratio() for x in a.flat];s=max(b for _,b in z)
    return np.array([a*(s//b) for a,b in z],dtype=object).reshape(a.shape),s
def archive(st,h):
    raw=b''.join(x.read_bytes() for x in sorted((root/'custody/T1D-archives/parts'/f'CR-INT-T1D-{st}-reproducibility.zip').glob('part-*.bin')))
    assert sha(raw)==h
    return zipfile.ZipFile(io.BytesIO(raw))
save()
try:
    gram=root/'gram-evidence/custody/w02-int/r436-physical-gram'/name/'result.json'
    gg=json.loads(read(gram,'c729f01f6cc048ca7fd57aebc99accd20386a35e' if p else 'c338d53dbaef33644bee343703d9b86dcee486c1',True))
    assert gg['status']=='PASS_RECONSTRUCTED_PHYSICAL_GRAM'
    bk=archive('BK','805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac')
    bo=archive('BO','de9ed042d12afda71513b8110d0cf10cab84451e20aa4e7546d9dde2dfb54fb4')
    ex=npz(bk.read(name+'/exceptional.npz'));pd=npz(bk.read(name+'/physical_dictionary.npz'))
    def get(n):
        a=[x for x in bo.namelist() if Path(x).name==n];assert len(a)==1;return bo.read(a[0])
    wraw=get(name+'_normalization.npz');jraw=get(name+'_joint.npz')
    pins=('e85263de1ccc4ae6d6e3dc8cbcea03850e628c23bbc2070e412b4a7eaf8e6953','385a26a58a05ab1abd0d6556546ee0a30e0d4e0ff9fceb18660a6bc34d546b98') if p else ('387c5cb78c3a0f4ed93712f937a8131bb70473ef079a86ac95b2e4d5ff016adb','4897f63d421b3b13ca86bfdd2400ab8c0cb03c8024da24c3f8b821e0af2fde98')
    assert (sha(wraw),sha(jraw))==pins
    w=npz(wraw);w['indices']=npz(jraw)['indices']
    raw=get('bn_energy.py');assert sha(raw)=='11f2e6aadec7f1997366b50a081bd49e80a4f368b478c41bbec740d629190efa'
    (out/'bn_energy.py').write_bytes(raw);sys.path.insert(0,str(out))
    from bn_energy import I,D,pi,sqrtint
    if p:
        u=npz(read(root/'physical-evidence/custody/en/generated/merged/odd_merged_corrector.npz','9558261d14698861a6681c8f432c717f0496de898fd312ce8020f59b466c1284'))
        k=npz(read(root/'kernel-evidence/custody/w02-int/kernel-pilot/odd_kernel_corrector.npz','3e57b83839176ed9b7ee3f4d313199295e202ded',True))
        assert w['coefficient'].shape==(139,119) and u['coefficient'].shape==(507,368) and k['coefficient'].shape==(139,16)
        blocks=[w,u,k]
    else:
        u=npz(read(root/'physical-evidence/custody/w02-int/r421-even-energy/even_merged_corrector.npz','b0d7c5dd087297428d0c6f07cfddbc030601ce45e0e76f057a1c988429ca875b'))
        assert w['coefficient'].shape==(141,121) and u['coefficient'].shape[1]==128
        blocks=[w,u]
    ev=root/'receiver-evidence/custody/w02-int'/('r33a-receiver' if p else 'r423-even-receiver')
    co=npz(read(ev/'trial-coordinates.npz','4c6bf100e48b221bc070ad48d54ff9d65dc5ac62210b7ddc61057a57ac52d650' if p else '592597da454f68eab1116361f89f02a79f53c5fe2b0290fd2dff30ca583bdf1b'))
    q,qs=obj(co['Q']),int(co['Qscale']);x,xs=obj(co['X']),int(co['Xscale'])
    d,n=q.shape;assert (d,n)==((119,33) if p else (121,5)) and x.shape==((384,33) if p else (128,5))
    ids=sorted(set(map(int,np.concatenate([a['indices'] for a in blocks]))))
    assert all(j>p and j%2==p for j in ids)
    ix={j:i for i,j in enumerate(ids)}
    S=10**90;B=np.zeros((len(ids),n),dtype=object);ec=F(0);start=0
    coord=[(q,qs)]+([(x[:368],xs),(x[368:],xs)] if p else [(x,xs)])
    for a,(z,zs) in zip(blocks,coord):
        c=obj(a['coefficient']);cs=int(a['coefficient_scale']);e=F(str(a['coefficient_error']))
        assert c.shape[1]==z.shape[0] and len(a['indices'])==c.shape[0] and len(set(map(int,a['indices'])))==len(a['indices']) and e>=0
        b=c@z*S//(cs*zs)
        B[[ix[int(j)] for j in a['indices']]]+=b
        ec+=e*op(z,zs)+F(rt(b.size),S)
    bn=norm(B,S)
    r.update(status='TRIAL_SYNTHESIS_ATTACHED',physical_support=len(ids),candidate_columns=n,coefficient_radius=str(ec),coefficient_norm_upper=str(bn));save()
    # Reproduce the BO directed weighted overlap identity with a higher grid.
    # p_n=cos(n*pi*(x+2)/4), lift=p_n-r_n*p_p, r_n=(1/4+w_p^2)/(1/4+w_n^2).
    # Thus <g,lift>=0 exactly, and F*lift=N*T*lift without pole projection.
    j=pd['indices'];weights=pd['weights'];E=obj(ex['E']);ES=int(ex['scale']);ws=int(pd['weight_scale'])
    assert E.shape==(len(j),d) and ws==10**8
    ci=lambda a,b:-((-a)//b)
    const=[4/pi,2*sqrtint(2)/pi];clo=[v.l*S//D for v in const];chi=[ci(v.h*S,D) for v in const]
    def term(k):
        if k==0:return S,S
        t=k%8;sg=(1 if 1<=t<=3 else -1 if 5<=t<=7 else 0)*(1 if k>0 else -1)
        l,h=clo[t%2],chi[t%2]
        return (sg*l if sg>=0 else sg*h)//abs(k),ci(sg*h if sg>=0 else sg*l,abs(k))
    def mul(l,h,a,b):
        v=(l*a,l*b,h*a,h*b);return min(v)//S,ci(max(v),S)
    sq2=isqrt(2*S*S);wr=[isqrt(int(v)*S*S//ws) for v in weights]
    def raw(jj,n,i):
        if not p and jj==0:l,h=(sq2,sq2+1) if n==0 else (0,0)
        else:
            l,h=term(jj-2*n);u,v=term(jj+2*n);l,h=(l+u,h+v) if not p else (l-v,h-u)
            if ((n+p)//2)%2:l,h=-h,-l
        return mul(l,h,wr[i],wr[i]+1)
    rr=[]
    for k in ids:
        v=(F(1,4)+(p*pi/4)**2)/(F(1,4)+(int(k)*pi/4)**2)
        rr.append((v.l*S//D,ci(v.h*S,D)))
    # Contract rowwise with the actual trial synthesis before N, reducing the
    # large object multiplication to 5 or 33 columns rather than full rank.
    T=np.empty((len(j),n),dtype=object);maxrad=0;rowbound=0
    for i,jj in enumerate(j):
        l0,h0=raw(int(jj),p,i);mid=[]
        for k,(rl,rh) in zip(ids,rr):
            l,h=raw(int(jj),k,i);a,b=mul(l0,h0,rl,rh);l,h=l-b,h-a;m=(l+h)//2
            mid.append(m);maxrad=max(maxrad,m-l,h-m)
        row=np.array(mid,dtype=object)
        rowbound+=sum(int(t)**2 for t in row)
        T[i]=row@B//S
        if i%512==0:print('physical quotient rows',i,'/',len(j),flush=True)
    raw_error=F(rt(len(j)*len(ids))*maxrad,S)
    raw_norm=F(rt(rowbound),S)
    # Use Frobenius for primitive overlap; N has independently certified Gram.
    dE=F(str(ex['dE']));nn=sqrtup(1+dE)
    prod_error=raw_error*bn+(raw_norm+raw_error)*ec+F(rt(T.size),S)
    H=E.T@T//ES
    error=nn*prod_error+F(rt(H.size),S)
    r.update(status='DIRECT_CONSTRAINT_ENCLOSURE',overlap_radius=str(raw_error),constraint_radius=str(error),constraint_center_norm=str(norm(H,S)));save()
    # Numerical pseudoinverse only proposes L. Check all residual terms exactly.
    A=np.array(H,dtype=float)/float(S);L=np.linalg.pinv(A,rcond=0)
    l,ls=dyadic(L);R=l@H-ls*S*np.eye(n,dtype=object)
    res=op(R,ls*S);ln=op(l,ls);charged=res+ln*error
    np.savez_compressed(out/'quotient-rank.npz',center=strs(H),scale=str(S),error=str(error),left_inverse=strs(l),left_scale=str(ls),residual=str(res),charged=str(charged),indices=np.array(ids))
    r.update(status='PASS_TRIAL_QUOTIENT_RANK' if charged<1 else 'STOP_QUOTIENT_RANK',candidate_columns=n,verified_rank=n if charged<1 else 0,left_inverse_residual=str(res),left_inverse_norm=str(ln),charged_residual=str(charged),charged_residual_diagnostic=float(charged),output_sha256=sha((out/'quotient-rank.npz').read_bytes()),remaining=['independent derivation of original lift/corrector coefficient enclosure radii','directed action and tail chain including moment cancellation','signed source identity and form-domain review'])
    save();print(json.dumps(r,indent=2),flush=True);assert charged<1
except Exception as exc:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
