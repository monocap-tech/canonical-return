"""R5.6m targeted Z norm and pole-action scalar allowance reconciliation.
No new full comparator or eigenbasis solve. V/Y actions remain inherited.
"""
import hashlib,io,json,re,sys,subprocess,tempfile,zipfile,shutil
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
from scipy.linalg import solve
base=Path('custody/w02-int');out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
S=2**26;U=2**21;C=F(8,35);T=2**63
r={'status':'INCOMPLETE','scope':'independent targeted Z norm reconstruction and retained pole-action scalar reconciliation; V/Y actions inherited','promotion':'WITHHELD','standing_conditional_index':202,'parities':{}}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def root(n):return isqrt(n)+(isqrt(n)**2<n)
def ceil(a,b):return -((-a)//b)
def get(c,p):
    if subprocess.run(['git','cat-file','-e',c+'^{commit}'],capture_output=True).returncode:
        subprocess.run(['git','fetch','--no-tags','--depth=1','origin',c],check=True)
    return subprocess.check_output(['git','show',c+':'+str(p)])
def arc(name,pin,tmp):
    path=Path(tmp)/name;parts=sorted((Path('custody/T1D-archives/parts')/name).glob('part-*.bin'));assert parts
    with path.open('wb') as f:
        for part in parts:
            with part.open('rb') as g:shutil.copyfileobj(g,f)
    with path.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==pin
    return zipfile.ZipFile(path)
def mx(a):return max(-int(a.min()),int(a.max()))
def sums(a,axis):
    assert a.dtype==np.int64 and mx(a)*a.shape[axis]<T
    return np.sum(np.abs(a),axis=axis,dtype=np.int64)
def squares(a,axis):
    s=sums(a,axis);ma=np.max(np.abs(a),axis=axis)
    assert all(int(x)*int(y)<T for x,y in zip(s,ma))
    return int(np.sum(a*a,axis=axis,dtype=np.int64).max())
def vnorm(a):return F(root(sum(int(x)**2 for x in a)),S)
def field(f,k):return F(str(f[k]))
def line(s,p):
    v=re.findall(p,s,re.M);assert len(v)==1,(p,v);return v[0]
save()
try:
    raw=(base/'r56l-pole-constant-attachment/result.json').read_bytes()
    assert blob(raw)=='8ccefb73a2281e619afe09ef7685d6c255f65bbf'
    parent=json.loads(raw);assert parent['status']=='PASS_INDEPENDENT_POLE_CONSTANT_VECTOR_ENCLOSURES'
    raw=(base/'r56j-variational-attachment/result.json').read_bytes()
    assert blob(raw)=='96e2fb720388c29ea75b9ca8efb3a0997c219921'
    j=json.loads(raw);assert j['status']=='PASS_CONDITIONAL_VARIATIONAL_IDENTITIES_AND_SCALAR_LEDGER'
    raw=(base/'r434-bk-replay-preflight/result.json').read_bytes()
    assert blob(raw)=='1b6abdc5bd1382b99d27ae3d4f0fe2455129f565'
    pre=json.loads(raw)
    with tempfile.TemporaryDirectory() as tmp,arc('CR-INT-T1D-BK-reproducibility.zip','805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac',tmp) as bk:
        for par,c,pin,m,ridge,bipin in [
            ('even','dc35fe371588cbd9e888291f87e98caac7329449','31a7a80100eb71270858f85a5bf7428b6a8cb698',5080,1024,'649b2ff7d909fa85bb3319489a25d236fb9285fb9c08f42e0f8240ff0e0291e9'),
            ('odd','d16f4e8205e624c67b08996a13be08c23b95b376','93325c11be252fc0e7e1beb16e93d26ef4a59854',5143,512,'184ea2bf757fd6f85958ac5e8df296c207cf73115e65bb91d6de9686852a8d7c')]:
            r['status']='RUNNING_'+par;save()
            path=base/'r56g-guarded-comparator'/par
            raw=get(c,path/'result.json');assert blob(raw)==pin
            rec=json.loads(raw);assert rec['status']=='PASS_GUARDED_PROPOSAL_FROZEN_COMPLEMENT_REPLAY'
            assert all(rec['comparator_reconstruction']['literal_grid_match'][k] for k in ('Lmat','Dmat','carr'))
            with arc(f'CR-INT-T1D-BI-{par}-projected-checkpoint.zip',bipin,tmp) as bi:
                raw=bi.read('bb_metric_input.npz')
                assert sha(raw)==pre['parities'][par]['manifest']['bb_metric_input.npz']['sha256']
                with np.load(io.BytesIO(raw),allow_pickle=False) as f:
                    L=f['Lmat'];D=f['Dmat'];assert L.dtype==D.dtype==np.int64 and L.shape==(960,m) and D.shape==(960,960)
                    assert np.array_equal(D,D.T) and mx(D)+S//ridge<T
            D.flat[::961]+=S//ridge
            z=solve(D.astype(float)/S,L.astype(float)/S,assume_a='pos',check_finite=False)
            z=np.rint(z*U);assert np.all(np.isfinite(z)) and np.max(np.abs(z))<2**31
            Z=z.astype(np.int64);del z,L,D
            row,col=squares(Z,1),squares(Z,0)
            assert row<2**53
            # Every product and partial sum in this contraction is bounded by row.
            gram=np.ascontiguousarray(Z)@np.asfortranarray(Z.T)
            assert gram.dtype==np.int64 and np.array_equal(gram,gram.T) and mx(gram)<=row
            assert int(np.diag(gram).max())==row
            for a,b in [(0,0),(959,959),(480,480),(0,959),(119,733)]:
                assert int(gram[a,b])==sum(int(x)*int(y) for x,y in zip(Z[a],Z[b]))
            g=int(sums(gram,1).max());rs=int(sums(Z,1).max());cs=int(sums(Z,0).max())
            nz=F(min(root(rs*cs),root(g)),U)
            dots=[d for d in rec['integer_dot_receipts'] if d['script']=='r435_frozen_basis.log']
            assert dots[0]['shape']==[960,m,960]
            assert row==int(dots[0]['a'])==int(dots[0]['b'])==int(dots[0]['absolute_bound'])
            assert col==int(dots[1]['b'])==int(dots[2]['b'])==int(dots[3]['b'])
            assert mx(Z)==rec['guarded_casts']['Zi']['abs']
            assert nz==F(j['parities'][par]['implied_nz_not_independently_verified'])
            fpath=out/f'Zi-{par}.npz';np.savez_compressed(fpath,Zi=Z.astype(np.int32),scale=U,ridge_denominator=ridge)
            q={'Z_shape':[960,m],'Z_abs':mx(Z),'row_square_max':row,'column_square_max':col,'gram_row_abs_max':g,'Z_row_abs_max':rs,'Z_column_abs_max':cs,'norm_upper':str(nz),'receipt_fingerprint_match':True,'retained_Z_sha256':sha(fpath.read_bytes()),'channels':{}}
            r['parities'][par]=q
            del Z,gram;save()
            nv=F(line(get(c,path/'az_base.log').decode(),r'^AZ V norm (\S+) '))
            ny=F(line(get(c,path/'bi_schur.log').decode(),r'^BA Y norm (\S+) '))
            assert nv>0 and ny>0
            q['inherited_nv']=str(nv);q['inherited_ny']=str(ny)
            pole=bk.read(par+'/pole.npz');assert sha(pole)==parent['parities'][par]['archive_pole_sha256']
            name=f'pole_correction_{ridge}.npz';raw=get(c,path/name);assert sha(raw)==rec['output_hashes'][name]
            logs=get(c,path/'r435_frozen_basis.log').decode()
            with np.load(io.BytesIO(pole),allow_pickle=False) as a,np.load(io.BytesIO(raw),allow_pickle=False) as f:
                ev=F(root(m),S);ey=F(root(960),S);errors={}
                for kind in ('pole','const') if par=='even' else ('pole',):
                    et,er,ep=(field(a,kind+k+'err') for k in ('T','R','P'))
                    for k,e in zip(('T','R','P'),(et,er,ep)):
                        assert e==F(parent['parities'][par]['vectors'][kind+k]['archived_error'])
                    e=et+nv*er+ev+C*(nz*(ny*er+ey+ep)+ev)+ev
                    assert e==F(line(logs,r'^BJ residual '+kind+r' norm \S+ error (\S+) '))
                    errors[kind]=e;q['channels'][kind]={'raw_residual_error':str(e),'status':'PASS_SCALAR_RECOMPOSITION_WITH_INHERITED_V_Y'}
                eg=errors['pole'];pg=f['pg']
                if par=='even':
                    alo,ahi=field(a,'a0lo'),field(a,'a0hi');a0=int(alo*S);assert a0>S
                    ea=max(abs(F(a0,S)-alo),abs(F(a0,S)-ahi))
                    h=f['const_cross'];assert h.shape==(m,) and h.dtype==np.int64
                    hr=[ceil(int(x)*S,a0) for x in h]
                    assert all(x*a0//S==int(y) for x,y in zip(hr,h))
                    # Because a0>S, each preimage is unique.
                    hn=vnorm(hr)
                    eh=ahi*errors['const']+ea*hn+ev
                    assert eh==field(f,'const_cross_error')
                    slo,shi=field(a,'s0lo'),field(a,'s0hi');s=int(slo*S)
                    es=max(abs(F(s,S)-slo),abs(F(s,S)-shi))
                    assert int(pg[-1])==s
                    eg+=es
                    q['channels']['const'].update(raw_cross_norm=str(hn),scaled_cross_error=str(eh),unique_raw_cross_recovered=m)
                assert eg==field(f,'eg')
                coef=field(f,'coef');glo,ghi=field(a,'gnormlo'),field(a,'gnormhi')
                assert coef==F(int(S/ghi),S)
                pn=vnorm(pg);pe=coef*(2*pn*eg+eg*eg)+(1/glo-coef)*(pn+eg)**2+F(2*len(pg),S)
                assert pe==field(f,'pe')==F(j['parities'][par]['pole_error'])
                q['projection_error']=str(pe);q['pole_action_error']=str(eg)
            save()
    r['status']='PASS_TARGETED_Z_NORM_AND_POLE_ACTION_SCALAR_RECONCILIATION'
    r['remaining']=['independent V/Y norm and actual dense trial-action contractions','original BB metric and remaining dynamic acceptance paths','original signed Weil normalization and outer lift/action chain','later exceptional-sector reduction to 202 and Lean']
    save()
except Exception as e:r.update(status='FAILED',error=repr(e));save();raise
