"""R5.6n: targeted V/Y reconstruction, independent norm and exact vector actions.
No full terminal comparator rebuild or spectral eigensolve.
"""
import hashlib,io,json,os,sys,subprocess,tempfile,zipfile,shutil
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import numpy as np
from scipy.linalg import cho_factor,cho_solve
root=Path.cwd();base=root/'custody/w02-int';out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True)
par=sys.argv[2];assert par in ('even','odd');p=int(par=='odd')
S=2**26;U=2**21;T=2**63
r={'status':'INCOMPLETE','parity':par,'scope':'targeted V/Y norm and literal pole action replay','promotion':'WITHHELD','standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def hashbytes(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def sha(path):
    with Path(path).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def get(c,path):
    if subprocess.run(['git','cat-file','-e',c+'^{commit}'],capture_output=True).returncode:
        subprocess.run(['git','fetch','--no-tags','--depth=1','origin',c],check=True)
    # git show needs a repository-relative path; an absolute runner path is not a tree path.
    rel=Path(path).resolve().relative_to(root.resolve()).as_posix()
    return subprocess.check_output(['git','show',c+':'+rel])
def arc(name,pin,tmp):
    parts=sorted((root/'custody/T1D-archives/parts'/name).glob('part-*.bin'));assert parts
    if len(pin)==40:
        assert len(parts)==1 and blob(parts[0].read_bytes())==pin
        return zipfile.ZipFile(parts[0])
    path=Path(tmp)/name
    with path.open('wb') as f:
        for part in parts:
            with part.open('rb') as g:shutil.copyfileobj(g,f)
    assert sha(path)==pin
    return zipfile.ZipFile(path)
def mx(a):return max(-int(a.min()),int(a.max()))
def ceilroot(n):return isqrt(n)+(isqrt(n)**2<n)
def safe(x):assert 0<=x<T,x;return x
def sums(a,axis):
    safe(mx(a)*a.shape[axis])
    return np.sum(np.abs(a),axis=axis,dtype=np.int64)
def norm(A,label,expected,sqexpected):
    n,k=A.shape;row=0;cs=np.zeros(k,np.int64);ss=np.zeros(k,np.int64)
    bound=mx(A);safe(bound*n);safe(bound*k);safe(bound*bound*n)
    for l in range(0,n,256):
        a=A[l:l+256].astype(np.int64)
        row=max(row,int(sums(a,1).max()));cs+=sums(a,0);ss+=np.sum(a*a,axis=0,dtype=np.int64)
    sq=int(ss.max());assert sq==sqexpected and sq<2**53
    # Arbitrary summation order is safe by the exact Cauchy cap.
    af=np.asfortranarray(A,dtype=np.int64);gm=0
    for l in range(0,k,256):
        g=np.ascontiguousarray(af[:,l:l+256].T)@af
        assert g.dtype==np.int64 and mx(g)<=sq
        assert np.array_equal(g[np.arange(len(g)),l+np.arange(len(g))],ss[l:l+len(g)])
        for i,j in [(0,0),(len(g)-1,k-1)]:
            assert int(g[i,j])==sum(int(x)*int(y) for x,y in zip(af[:,l+i],af[:,j]))
        gm=max(gm,int(sums(g,1).max()))
    nv=F(min(ceilroot(row*int(cs.max())),ceilroot(gm)),U)
    assert nv==expected,(label,nv,expected)
    print(label,'norm verified',nv,flush=True)
    return {'norm':str(nv),'column_square_max':sq,'row_abs_max':row,'column_abs_max':int(cs.max()),'gram_row_abs_max':gm,'max_abs':bound}
def action(A,b,label):
    assert A.shape[0]==len(b) and b.dtype==np.int64
    bq=sum(int(x)**2 for x in b);v=[]
    for l in range(0,A.shape[1],256):
        a=np.ascontiguousarray(A[:,l:l+256].T,dtype=np.int64)
        safe(mx(a)**2*a.shape[1])
        aq=int(np.sum(a*a,axis=1,dtype=np.int64).max())
        cap=safe(isqrt(aq*bq))
        c=a@b
        assert c.dtype==np.int64 and mx(c)<=cap
        for i in (0,len(c)-1):assert int(c[i])==sum(int(x)*int(y) for x,y in zip(a[i],b))
        v.append(c//U)
    a=np.concatenate(v);print(label,'entries',len(a),'abs',mx(a),flush=True);return a
save()
try:
    raw=(base/'r56m-trial-norm-action/result.json').read_bytes();assert blob(raw)=='5d979eae0fbf8eed3143958b327d2b0a2d9fadb6'
    parent=json.loads(raw);assert parent['status']=='PASS_TARGETED_Z_NORM_AND_POLE_ACTION_SCALAR_RECONCILIATION'
    old=parent['parities'][par];zpath=base/'r56m-trial-norm-action'/f'Zi-{par}.npz';assert sha(zpath)==old['retained_Z_sha256']
    with np.load(zpath,allow_pickle=False) as f:
        Z=f['Zi'];assert Z.dtype==np.int32 and int(f['scale'])==U
        ridge=int(f['ridge_denominator'])
    assert ridge==(512 if p else 1024)
    c,pin,stage,azpin,bipin,n,m=(('d16f4e8205e624c67b08996a13be08c23b95b376','93325c11be252fc0e7e1beb16e93d26ef4a59854','BA','82b22301416f6c99c6682a1b8f5cb3d6ff7ab3bd','184ea2bf757fd6f85958ac5e8df296c207cf73115e65bb91d6de9686852a8d7c',12811,5143) if p else ('dc35fe371588cbd9e888291f87e98caac7329449','31a7a80100eb71270858f85a5bf7428b6a8cb698','BD','9338ddf46e24310e257190b6ea0ffa09fe9c8805','649b2ff7d909fa85bb3319489a25d236fb9285fb9c08f42e0f8240ff0e0291e9',12619,5080))
    path=base/'r56g-guarded-comparator'/par
    raw=get(c,path/'result.json');assert blob(raw)==pin
    rec=json.loads(raw);assert rec['status']=='PASS_GUARDED_PROPOSAL_FROZEN_COMPLEMENT_REPLAY'
    r['source_receipt']=c
    pre=json.loads((base/'r434-bk-replay-preflight/result.json').read_text());wanted=pre['parities'][par]['manifest']
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)/'work';work.mkdir()
        with arc(f'CR-INT-T1D-{stage}-reproducibility.zip',azpin,tmp) as az:
            for f in az.infolist():
                if not f.is_dir() and Path(f.filename).name==f.filename:(work/f.filename).write_bytes(az.read(f))
        for name in ('az_prepare.py','az_fast_gram.py','az_solve.py'):
            assert sha(work/name)==rec['source_hashes'][name]
        for name in ('r435_cross.py','ar_signed.py','r53b_checked_product.py'):
            b=get(c,path/name)
            assert hashbytes(b)==(rec['source_hashes'][name] if name=='r435_cross.py' else rec['integer_product_source_hashes'][name])
            (work/name).write_bytes(b)
        for name in ('aq_deficits.npz','as_surplus.npz','aw_low_bounds.npz'):
            assert sha(work/name)==wanted[name]['sha256']
        with arc(f'CR-INT-T1D-BI-{par}-projected-checkpoint.zip',bipin,tmp) as bi:
            b=bi.read('az_carr.npy');assert hashbytes(b)==wanted['az_carr.npy']['sha256'];(work/'az_carr.npy').write_bytes(b)
        env=os.environ.copy();env.update(OPENBLAS_NUM_THREADS='4',NUMBA_NUM_THREADS='4',PYTHONUNBUFFERED='1')
        def run(name,*args):
            r['status']='RUNNING_'+name+'_'+''.join(args);save()
            with (out/(name[:-3]+('-'+'-'.join(args) if args else '')+'.log')).open('w') as f:
                proc=subprocess.Popen([sys.executable,name,*args],cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
                for l in proc.stdout:print(l,end='',flush=True);f.write(l);f.flush()
                assert proc.wait()==0
        run('az_prepare.py')
        for name,pin in rec['grid_hashes'].items():assert sha(work/name)==pin,name
        r['grid_sha256']=rec['grid_hashes'];save()
        run('az_solve.py');assert sha(work/'az_V.npy')==rec['base_checkpoint_hashes']['az_V.npy']['actual']
        r['V_sha256']=sha(work/'az_V.npy')
        V=np.load(work/'az_V.npy',mmap_mode='r',allow_pickle=False);assert V.dtype==np.int32 and V.shape==(n,m)
        vd=next(d for d in rec['integer_dot_receipts'] if d['script']=='az_base.log')
        r['V_norm']=norm(V,'V',F(old['inherited_nv']),int(vd['a']));save()
        run('r435_cross.py','select')
        for i in range(4):run('r435_cross.py',f'G{i}')
        G=np.empty((960,n),np.int64)
        for i in range(4):
            a,b=i*n//4,(i+1)*n//4
            with np.load(work/f'az_cross_G{i}.npz',allow_pickle=False) as f:G[:,a:b]=f['mat']
        H=np.load(work/'az_H.npy',mmap_mode='r',allow_pickle=False)
        hf=np.empty((n,n),dtype=np.float64,order='F')
        for l in range(0,n,256):hf[l:l+256]=H[l:l+256]/S
        cf=cho_factor(hf,lower=True,overwrite_a=True,check_finite=False)
        y=cho_solve(cf,G.T.astype(float)/(2**25),check_finite=False);y=np.rint(y*U)
        assert np.all(np.isfinite(y)) and np.max(np.abs(y))<2**31
        Y=y.astype(np.int64);del y,cf,hf,G,H
        assert mx(Y)==rec['guarded_casts']['Y']['abs']
        yd=next(d for d in rec['integer_dot_receipts'] if d['script']=='bi_schur.log')
        r['Y_norm']=norm(Y,'Y',F(old['inherited_ny']),int(yd['a']));save()
        with arc('CR-INT-T1D-BK-reproducibility.zip','805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac',tmp) as bk:
            raw=bk.read(par+'/pole.npz')
        lparent=json.loads((base/'r56l-pole-constant-attachment/result.json').read_text())
        assert hashbytes(raw)==lparent['parities'][par]['archive_pole_sha256']
        name=f'pole_correction_{ridge}.npz';b=get(c,path/name);assert hashbytes(b)==rec['output_hashes'][name]
        r['channels']={};retained={}
        with np.load(io.BytesIO(raw),allow_pickle=False) as a,np.load(io.BytesIO(b),allow_pickle=False) as f:
            for kind in ('pole','const') if not p else ('pole',):
                tv,rv,pv=(a[kind+x] for x in ('T','R','P'))
                vr=action(V,rv,kind+' V');yr=action(Y,rv,kind+' Y')
                safe(mx(yr)+mx(pv));zr=action(Z,yr-pv,kind+' Z')
                safe(mx(tv)+mx(vr)+8*mx(zr));v=tv-vr+8*zr//35
                for key,x in [('vr',vr),('yr',yr),('zr',zr),('raw',v)]:retained[kind+'_'+key]=x
                if kind=='pole':
                    if not p:
                        s=int(F(str(a['s0lo']))*S);v=np.r_[v,s]
                    assert np.array_equal(v,f['pg'])
                else:
                    a0=int(F(str(a['a0lo']))*S);safe(mx(v)*a0)
                    assert np.array_equal(v*a0//S,f['const_cross'])
                r['channels'][kind]={'coordinates':len(v),'literal_match':True,'error_allowance':old['channels'][kind]['raw_residual_error']}
                save()
        np.savez_compressed(out/'trial-actions.npz',**retained)
        r['action_witness_sha256']=sha(out/'trial-actions.npz')
        r['status']='PASS_VY_NORMS_AND_LITERAL_POLE_ACTIONS'
        r['remaining']=['original BB metric and remaining dynamic paths','original signed Weil normalization and outer lift/action chain','later exceptional-sector reduction to 202 and Lean']
        save()
except Exception as e:r.update(status='FAILED',error=repr(e));save();raise
