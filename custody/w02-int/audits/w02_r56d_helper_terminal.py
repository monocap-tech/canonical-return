"""R5.6d: exact archive/helper and terminal non-dot input range audit.
No proposal solve, dense Gram rebuild, or independent analytic admission.
"""
import hashlib,json,sys,zipfile,tempfile,subprocess
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
base=Path('custody/w02-int'); arc=Path('custody/T1D-archives/parts')
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','scope':'archive helper identity, literal BB scale and terminal input ranges; conditional on R5.3b custody; no proposal conversion or theorem certification','standing_conditional_index':202,'parities':{}}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def filehash(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def openarc(name,pin,kind,tmp):
    parts=sorted((arc/name).glob('part-*.bin'));assert parts,name
    if kind=='blob':
        assert len(parts)==1 and blob(parts[0].read_bytes())==pin,name
        return zipfile.ZipFile(parts[0])
    p=Path(tmp)/name
    with p.open('wb') as f:
        for x in parts:
            with x.open('rb') as g:
                import shutil
                shutil.copyfileobj(g,f)
    assert filehash(p)==pin,name
    return zipfile.ZipFile(p)
def bound(a):
    assert a.dtype.kind=='i' and a.dtype.itemsize<=8 and a.size
    return max(-int(a.min()),int(a.max()))
def member(z,n,tmp):
    p=Path(tmp)/Path(n).name
    with z.open(n) as f,p.open('wb') as g:
        import shutil
        shutil.copyfileobj(f,g)
    return p
def safe(v):assert 0<=v<2**63,v;return v
def ceil(a,b):return -((-a)//b)
T=2**63;S=2**26;U=2**21;B=ceil(T-1,10**9);J=2**42
save()
try:
    inv=json.loads((base/'r56a-acceptance-inventory/result.json').read_text())
    assert inv['status']=='PASS_STATIC_INVENTORY_WITH_OPEN_REACHABILITY'
    byhash={x['sha256']:x for x in inv['files']}
    oldraw=subprocess.check_output(['git','show','HEAD:custody/w02-int/r434-bk-replay-preflight/result.json'])
    assert blob(oldraw)=='1b6abdc5bd1382b99d27ae3d4f0fe2455129f565'
    old=json.loads(oldraw);assert old['status']=='PASS_BK_FROZEN_PREFLIGHT'
    with tempfile.TemporaryDirectory() as tmp:
        bk=openarc('CR-INT-T1D-BK-reproducibility.zip','805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac','sha',tmp)
        for p,par,stage,ap,bp in [(0,'even','BD','9338ddf46e24310e257190b6ea0ffa09fe9c8805','649b2ff7d909fa85bb3319489a25d236fb9285fb9c08f42e0f8240ff0e0291e9'),(1,'odd','BA','82b22301416f6c99c6682a1b8f5cb3d6ff7ab3bd','184ea2bf757fd6f85958ac5e8df296c207cf73115e65bb91d6de9686852a8d7c')]:
            a={'helpers':{},'literal_inputs':{},'derived_bounds':{}};r['parities'][par]=a
            with openarc(f'CR-INT-T1D-{stage}-reproducibility.zip',ap,'blob',tmp) as az:
                for n in ('ax_arithmetic.py','aq_scan.py','am_prime.py','am_high.py','au_exterior.py'):
                    b=az.read(n);h=sha(b);q=byhash[h];assert blob(b)==q['blob']
                    a['helpers'][n]={'sha256':h,'blob':q['blob'],'archive':stage,'inventory_path':q['path']}
                assert b"split('counts=[]')[0]" in az.read('au_exterior.py')
                assert b"split('weights=[]; tables=[]')[0]" in az.read('ax_arithmetic.py')
            wanted=old['parities'][par]['manifest']
            with openarc(f'CR-INT-T1D-BI-{par}-projected-checkpoint.zip',bp,'sha',tmp) as bi:
                for n in (f'bb_metric_{p}.npz','bb_metric_input.npz','az_carr.npy'):
                    path=member(bi,n,tmp);assert filehash(path)==wanted[n]['sha256']
                    if n.startswith('bb_metric_') and n!='bb_metric_input.npz':
                        with np.load(path,allow_pickle=False) as f:
                            assert int(f['scale'])==10**9
                            lo,hi=f['Klo'],f['Khi'];assert lo.shape==hi.shape==(960,960) and lo.dtype==hi.dtype==np.int64 and np.all(lo<=hi)
                            v=max(bound(lo),bound(hi));safe(v*S)
                            a['literal_inputs']['metric']={'sha256':wanted[n]['sha256'],'scale':int(f['scale']),'endpoint_abs':v}
                    elif n=='bb_metric_input.npz':
                        with np.load(path,allow_pickle=False) as f:
                            for k in ('M','Lmat','Dmat'):
                                assert f[k].dtype==np.int64
                                a['literal_inputs'][k]={'abs':bound(f[k]),'shape':list(f[k].shape)}
                    else:
                        f=np.load(path,allow_pickle=False);assert f.shape==(960,) and f.dtype==np.int64 and len(np.unique(f))==960 and np.all(f>0) and np.all(f%2==p) and int(f.max())<56_000_000
                        a['literal_inputs']['carrier_max']=int(f.max())
                    path.unlink()
            with np.load(member(bk,par+'/exceptional.npz',tmp),allow_pickle=False) as f:
                E=f['E'];assert E.dtype==np.int32 and int(f['scale'])==2**23
                a['literal_inputs']['frozen_E']={'abs':bound(E),'shape':list(E.shape),'dtype':str(E.dtype)}
            with np.load(member(bk,par+'/pole.npz',tmp),allow_pickle=False) as f:
                ds=a['derived_bounds'];maxres=0
                for k in ('pole','const') if p==0 else ('pole',):
                    tv,rv,pv=(f[k+x] for x in ('T','R','P'))
                    assert tv.dtype==rv.dtype==pv.dtype==np.int64
                    btv,brv,bpv=map(bound,(tv,rv,pv))
                    ds[k+'_yr_minus_pv']=safe(J+bpv)
                    ds[k+'_residual_guard']=safe(btv+J+8*J)
                    res=safe(btv+J+ceil(8*J,35))
                    a['literal_inputs'][k]={'T_abs':btv,'R_abs':brv,'P_abs':bpv}
                    if k=='pole':maxres=res
                    else:
                        a0=int(F(str(f['a0lo']))*S);assert a0>=0
                        ds['const_preproduct']=safe(res*a0) if res*a0<T else 'OPEN_LITERAL_H_REQUIRED'
                        ss=int(F(str(f['s0lo']))*S);safe(abs(ss))
                        dd=int(F(str(f['b0']))*S/2);safe(abs(dd))
                        maxres=max(maxres,abs(ss))
                glo,ghi=F(str(f['gnormlo'])),F(str(f['gnormhi']));assert 0<glo<=ghi
                co=int(S/ghi);safe(co)
                a['literal_inputs']['projection_co']=co
                ds['pg_abs_before_square_guard']=safe(maxres)
            # Under successful split contract, //Zs yields abs <= J; gain is bounded
            # independently of the later max guard, as are ridge and base update.
            ds=a['derived_bounds'];ds['ridge_add']=safe(a['literal_inputs']['Dmat']['abs']+S//(512 if p else 1024))
            ds['F3_sym_sum']=safe(2*J);ds['gain_abs']=safe(3*J);ds['gain_times_8']=safe(24*J)
            ds['M_after_gain']=safe(a['literal_inputs']['M']['abs']+ceil(24*J,35))
            ds['projection_q_abs_after_square_guard']=ceil(T-1,S)
            # The original runtime product and subtraction guards are required.
            ds['projection_r_abs_after_product_guard']=ceil(T-1,S)
            save()
        bk.close()
    r['status']='PASS_LITERAL_INPUT_AND_HELPER_ARCHIVE_AUDIT_WITH_OPEN_TERMINAL_EDGES'
    r['remaining']=['exact dynamic runtime attachment beyond pinned archive extraction','AX phase analytic and BB builder arithmetic review','const residual scaling if conservative bound insufficient','proposal float-to-int ranges and Q*lam residual product','independent math/runtime and Lean']
    save()
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
