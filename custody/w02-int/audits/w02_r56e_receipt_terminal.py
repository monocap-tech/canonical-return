"""R5.6e: receipt-ordered exact dot bounds for terminal non-dot arithmetic.
No eigensolve, proposal regeneration, or dense matrix arithmetic.
"""
import hashlib,json,sys,subprocess,tempfile,zipfile,io,shutil
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
base=Path('custody/w02-int');out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','scope':'conditional receipt-ordered terminal range audit; no float proposal or mathematical admission','standing_conditional_index':202,'parities':{}}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def ceil(a,b):return -((-a)//b)
def root(x):return isqrt(x)+(isqrt(x)**2<x)
T=2**63;S=2**26;U=2**21;Qs=2**23
def safe(x):assert 0<=x<T,x;return x
def bounds(x):return max(-int(x.min()),int(x.max()))
def gitread(c,p):
    if subprocess.run(['git','cat-file','-e',c+'^{commit}'],capture_output=True).returncode:
        subprocess.run(['git','fetch','--no-tags','--depth=1','origin',c],check=True)
    return subprocess.check_output(['git','show',c+':'+str(p)])
save()
try:
    prev=json.loads((base/'r56d-helper-terminal/result.json').read_text())
    assert prev['status']=='PASS_LITERAL_INPUT_AND_HELPER_ARCHIVE_AUDIT_WITH_OPEN_TERMINAL_EDGES'
    parts=sorted(Path('custody/T1D-archives/parts/CR-INT-T1D-BK-reproducibility.zip').glob('part-*.bin'));assert parts
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'BK.zip'
        with path.open('wb') as f:
            for x in parts:
                with x.open('rb') as g:shutil.copyfileobj(g,f)
        with path.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()=='805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac'
        with zipfile.ZipFile(path) as bk:
            for p,par,c,pin,n,m,k in [(0,'even','a1c316f3a57487cb5ebbc9c583cf4b1a0667beab','209065d2bd89bb84162e19d76a269b8e64e45f2a',12619,5080,4960),(1,'odd','cfb0af4b9f2727c12dd8824091c466266b4ddae5','0b8582b32d40efcef2e7bd040528b2e534bfdbbd',12811,5143,5024)]:
                raw=gitread(c,base/'r53b-exact-comparator'/par/'result.json');assert blob(raw)==pin
                rec=json.loads(raw);assert rec['status']=='PASS_INTEGER_FROZEN_COMPLEMENT_REPLAY'
                assert all(rec['comparator_reconstruction']['literal_grid_match'][x] for x in ('M','Lmat','Dmat','carr'))
                d=[x for x in rec['integer_dot_receipts'] if x['script']=='r435_frozen_basis.log']
                for x in d:
                    a,b,v=map(int,(x['a'],x['b'],x['absolute_bound']));assert a>=0 and b>=0 and a*b<2**106 and v==isqrt(a*b)
                vals=[int(x['absolute_bound']) for x in d]
                N=m+1-p;e=N-k
                assert [x['shape'] for x in d[:6]]==[[960,m,960],[m,960,m],[m,960,m],[960,960,m],[m,960,m],[m,960,m]]
                assert [x['shape'] for x in d[-4:]]==[[k,N,k],[N,N,k],[e,N,e],[k,N,e]]
                a={'receipt_commit':c,'receipt_blob':pin,'dot_count':len(d),'ranges':{},'remaining':[]};r['parities'][par]=a
                ds=a['ranges'];lit=prev['parities'][par]['literal_inputs']
                # Source call order: Z Gram, split F1, direct F2, split F3.
                f1=ceil(safe(8192*vals[1]+vals[2]),U);f2=ceil(vals[3],U);f3=ceil(safe(8192*vals[4]+vals[5]),U)
                safe(2*f3);gain=safe(2*f1+f3);safe(8*gain)
                mb=safe(lit['M']['abs']+ceil(8*gain,35))
                ds.update(F1=f1,F2=f2,F3=f3,gain=gain,M_after_gain=mb)
                off=6
                def group(total,inner):
                    nonlocal_dummy=None
                    # Blocks are direct checked dots, one per 256-column chunk.
                    count=ceil(total,256)
                    return count,[[min(256,total-i*256),inner,1] for i in range(count)]
                with np.load(io.BytesIO(bk.read(par+'/pole.npz')),allow_pickle=False) as f:
                    for kind in ('pole','const') if p==0 else ('pole',):
                        got=[]
                        for total,inner in ((m,n),(960,n),(m,960)):
                            count,shapes=group(total,inner)
                            rows=d[off:off+count];assert [x['shape'] for x in rows]==shapes
                            got.append(ceil(max(int(x['absolute_bound']) for x in rows),U));off+=count
                        vr,yr,zr=got
                        tv,rv,pv=(f[kind+x] for x in ('T','R','P'))
                        assert tv.dtype==rv.dtype==pv.dtype==np.int64
                        assert tv.shape==(m,) and rv.shape==(n,) and pv.shape==(960,)
                        btv,bpv=bounds(tv),bounds(pv)
                        safe(yr+bpv);safe(btv+vr+8*zr)
                        res=safe(btv+vr+ceil(8*zr,35))
                        ds[kind]={'vr':vr,'yr':yr,'zr':zr,'residual_abs':res}
                        if kind=='pole':pg=res
                        else:
                            a0=int(F(str(f['a0lo']))*S);assert a0>=0;safe(a0)
                            ds['constant_scale_product']=safe(res*a0)
                            h=ceil(res*a0,S);ss=int(F(str(f['s0lo']))*S);dd=int(F(str(f['b0']))*S/2)
                            safe(abs(ss));safe(abs(dd))
                            pg=max(pg,abs(ss));mb=max(mb,h,abs(dd))
                    assert off==len(d)-4
                    co=int(S/F(str(f['gnormhi'])));safe(co)
                    sq=safe(pg*pg);q=ceil(sq,S);pr=safe(q*co);rr=ceil(pr,S)
                    mb=safe(mb+rr)
                    ds.update(pg_abs=pg,pg_square=sq,projection_q_times_co=pr,M_after_projection=mb)
                gram,mq,eg,cross=d[-4:]
                # Bounds on every Q entry and exact M row norm from successful
                # direct product receipts. This is not a float conversion proof.
                qmax=isqrt(int(gram['a']))
                rownorm=root(N*int(mq['a']))
                assert int(mq['b'])==int(gram['a'])
                ds['Q_abs']=qmax;ds['M_norm_bound_if_receipt_valid']=rownorm
                ds['gram_diagonal_subtraction']=safe(int(gram['absolute_bound'])+Qs**2)
                ds['E_gram_diagonal_subtraction']=safe(int(eg['absolute_bound'])+Qs**2)
                # S-scaled exact eigenvalues would lie in [-rownorm,rownorm].
                # Actual floating lambda must be independently bounded, not assumed.
                lam_cap=(T-1-int(mq['absolute_bound']))//max(1,qmax)
                ds['lambda_abs_sufficient_cap']=lam_cap
                ds['Qlambda_residual_if_lambda_le_norm_plus_one']=safe(int(mq['absolute_bound'])+qmax*(rownorm+1))
                a['remaining']=['prove actual lambda conversion and magnitude <= sufficient cap (not inferred from exact eigenvalue bound)','validate float proposal casts or replace by guarded integer witnesses','independent analytic AX/BB builder review and full dynamic closure']
                save()
    r['status']='PASS_RECEIPT_TERMINAL_RANGES_WITH_OPEN_PROPOSAL_CONVERSION'
    save()
except Exception as e:r.update(status='FAILED',error=repr(e));save();raise
