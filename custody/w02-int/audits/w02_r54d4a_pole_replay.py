"""R5.4d.4a replay the original BJ directed pole generator on pinned inputs."""
import hashlib,json,sys,zipfile,tempfile,shutil,subprocess,os
from pathlib import Path
from fractions import Fraction as F
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True)
par=sys.argv[2];assert par in ('even','odd');p=int(par=='odd')
ar=root/'custody/T1D-archives/parts'
rec=json.loads((root/'custody/w02-int/r54d-input-custody/result.json').read_text())
r={'status':'INCOMPLETE','parity':par,'scope':'original directed pole and constant producer replay; no independent analytic or Lean acceptance','inputs':{},'sources':{},'fields':{},'standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def digest(f):
    h=hashlib.sha256()
    for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()
save()
try:
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        def small(tag):
            parts=sorted((ar/f'CR-INT-T1D-{tag}-reproducibility.zip').glob('part-*.bin'))
            assert len(parts)==1 and sha(parts[0].read_bytes())==rec['archives'][tag]['sha256']
            return zipfile.ZipFile(parts[0])
        with small('BB') as bb,small('BJ') as bj:
            def manifest(z,n):return {name:h for h,name in (line.split() for line in z.read(n).decode().splitlines())}
            m=manifest(bj,par+'/bj_input_sha256.txt');om=manifest(bj,'bj_archive_sha256.txt')
            for tag,z,n in [('BB',bb,n) for n in ('ax_arithmetic.py','aq_scan.py','am_prime.py','am_high.py')]+[('BJ',bj,'pole_vectors.py')]:
                b=z.read(n);pin=next(x['sha256'] for x in rec['archives'][tag]['members'] if x['member']==n)
                assert sha(b)==pin
                (work/n).write_bytes(b);r['sources'][n]=pin
            for n in ('aq_deficits.npz','as_surplus.npz','aw_low_bounds.npz'):
                b=bb.read(n);assert sha(b)==m[n];(work/n).write_bytes(b);r['inputs'][n]=m[n]
            b=bj.read(par+'/pole.npz');assert sha(b)==om[par+'/pole.npz'];(work/'original.npz').write_bytes(b);r['original_sha256']=sha(b)
        with tempfile.TemporaryFile() as f:
            parts=sorted((ar/f'CR-INT-T1D-BI-{par}-projected-checkpoint.zip').glob('part-*.bin'));assert parts
            for part in parts:
                with part.open('rb') as src:shutil.copyfileobj(src,f)
            f.seek(0);assert digest(f)=={'even':'649b2ff7d909fa85bb3319489a25d236fb9285fb9c08f42e0f8240ff0e0291e9','odd':'184ea2bf757fd6f85958ac5e8df296c207cf73115e65bb91d6de9686852a8d7c'}[par]
            f.seek(0)
            with zipfile.ZipFile(f) as z:b=z.read('az_carr.npy')
            assert sha(b)==m['az_carr.npy'];(work/'az_carr.npy').write_bytes(b);r['inputs']['az_carr.npy']=m['az_carr.npy']
        # Check all fixed-width data operations preceding the scalar interval loop.
        W=10**8;N=56000000
        with np.load(work/'aq_deficits.npz',allow_pickle=False) as a,np.load(work/'as_surplus.npz',allow_pickle=False) as b,np.load(work/'aw_low_bounds.npz',allow_pickle=False) as low:
            d=low['d'];assert d.dtype==np.int64 and d.shape==(1024,)
            assert all(abs(int(x))<1000*W for x in d)
            for z,key in ((a,'b'),(b,'a')):
                j=z[f'j{p}'];w=z[f'{key}{p}'];assert j.dtype==w.dtype==np.int64 and j.shape==w.shape
                assert np.all(j>=1024) and np.all(j<N) and np.all(j%2==p) and len(np.unique(j))==len(j)
                assert np.all(w>0) and np.all(w<(100*W if key=='b' else W))
            assert not np.intersect1d(a[f'j{p}'],b[f'j{p}']).size
            carr=np.load(work/'az_carr.npy',allow_pickle=False);assert carr.dtype==np.int64 and carr.shape==(960,) and np.all(carr>0) and np.all(carr<N) and np.all(carr%2==p) and len(np.unique(carr))==960
            r['input_range_checks']='PASS'
        save()
        env=os.environ.copy();env.update(OPENBLAS_NUM_THREADS='1',PYTHONUNBUFFERED='1')
        with (out/'replay.log').open('w') as log:
            subprocess.run([sys.executable,'pole_vectors.py',str(p),str(work/'replayed.npz')],cwd=work,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
        shutil.copyfile(work/'replayed.npz',out/'replayed.npz');r['replayed_sha256']=sha((work/'replayed.npz').read_bytes())
        with np.load(work/'original.npz',allow_pickle=False) as a,np.load(work/'replayed.npz',allow_pickle=False) as b:
            assert set(a.files)==set(b.files)
            for k in sorted(a.files):
                equal=bool(np.array_equal(a[k],b[k])) and a[k].dtype==b[k].dtype
                r['fields'][k]={'literal_match':equal,'shape':list(b[k].shape),'dtype':str(b[k].dtype)}
                if k.endswith('err'):
                    e=F(str(b[k]));assert 0<=e<F(1,100000);r['fields'][k]['exact_error']=str(e)
            assert F(str(b['gnormlo']))>0 and F(str(b['gnormhi']))>=F(str(b['gnormlo']))
            r['vector_entries']=sum(b[k].size for k in b.files if k in ('poleT','poleR','poleP','constT','constR','constP'))
            r['all_fields_literal']=all(x['literal_match'] for x in r['fields'].values())
            assert r['all_fields_literal']
        r['status']='PASS_LITERAL_DIRECTED_POLE_REPLAY';save()
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
