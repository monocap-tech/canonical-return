"""R4.46b native census and R4.45a tail binary custody audit.
No changed frequency weights and no new eigensolver.
"""
import hashlib,io,json,sys,subprocess,tempfile,zipfile,shutil,os
from pathlib import Path
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]).resolve();mode=sys.argv[2];out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','mode':mode,'promotion':'WITHHELD','checks':[]}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def git(ref,path):return subprocess.check_output(['git','show',ref+':'+path])
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def arc(st,digest):
    p=root/'custody/T1D-archives/parts'/f'CR-INT-T1D-{st}-reproducibility.zip'
    raw=b''.join(x.read_bytes() for x in sorted(p.glob('part-*.bin')))
    assert sha(raw)==digest,(st,sha(raw))
    z=zipfile.ZipFile(io.BytesIO(raw));assert z.testzip() is None
    return z
pins={'AQ':'919b3b5922c74445259e511f8a91e5f65dbbcebbd2dc30c01fdfaee3d33b4c76','AS':'fb0ced8a42e2c0ee286f6b2f39df0125a41f78e2ed4a91945aaef17bab06fb0b','AW':'bb40cf5b9eea5237c8d5d315fae49647e9b04b273550b33056cb068f20309b3b'}
save()
try:
    if mode=='tail-hashes':
        for p,ref,rb,n in [('even','d18aa867cc64ca8d2b139c77470af30040cb7e8a','95508e8b71fc305b8c42293fe4450a0e2ddd994c',9),('odd','40fec50994b14fe8f6cade6d2eddb334de64af11','f9890d1b3027a61cf6c6c80e903a60b7a37d3a74',25)]:
            prefix=f'custody/w02-int/r445-structured-tails/{p}/'
            raw=git(ref,prefix+'result.json');assert blob(raw)==rb
            rec=json.loads(raw);assert rec['status']=='PASS_ORIGINAL_STRUCTURED_TAILS' and len(rec['records'])==n
            seen=set()
            for x in rec['records']:
                label=x['label'];assert label not in seen;seen.add(label)
                raw=git(ref,prefix+label+'/tail.npz');assert sha(raw)==x['tail_sha256']
                with np.load(io.BytesIO(raw),allow_pickle=False) as a:
                    from fractions import Fraction
                    k=list(map(int,a['cutoff'])).index(rec['cutoff'])
                    assert Fraction(str(a['tail'][k]))==Fraction(x['tail_squared'])
                r['checks'].append({'parity':p,'label':label,'sha256':sha(raw),'commit':ref});save()
        assert len(r['checks'])==34
        r['status']='PASS_TAIL_BINARY_REHASH'
    else:
        assert mode in ('AQ','AS','AW')
        z=arc(mode,pins[mode]);target={'AQ':'aq_deficits.npz','AS':'as_surplus.npz','AW':'aw_low_bounds.npz'}[mode]
        script={'AQ':'aq_scan.py','AS':'as_surplus.py','AW':'aw_low.py'}[mode]
        def member(name):
            a=[x for x in z.namelist() if Path(x).name==name];assert len(a)==1,(name,a);return a[0]
        original=z.read(member(target));source=z.read(member(script))
        with tempfile.TemporaryDirectory() as tmp:
            w=Path(tmp)
            for m in z.namelist():
                pp=Path(m);assert not pp.is_absolute() and '..' not in pp.parts
                if not m.endswith('/'):
                    dst=w/pp;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(z.read(m))
            work=w/Path(member(script)).parent
            dest=w/member(target);assert dest.parent==work,(dest,work)
            dest.unlink()
            proc=subprocess.run([sys.executable,script],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env=dict(os.environ,OPENBLAS_NUM_THREADS='1',PYTHONUNBUFFERED='1'))
            (out/'producer.log').write_text(proc.stdout)
            assert proc.returncode==0,(mode,proc.returncode,proc.stdout[-2000:])
            assert dest.is_file(),(mode,str(dest))
            new=dest.read_bytes()
            with np.load(io.BytesIO(original),allow_pickle=False) as a,np.load(io.BytesIO(new),allow_pickle=False) as b:
                assert set(a.files)==set(b.files)
                for k in a.files:
                    assert a[k].shape==b[k].shape and a[k].dtype==b[k].dtype and np.array_equal(a[k],b[k]),(mode,k)
                    r['checks'].append({'field':k,'shape':list(a[k].shape),'dtype':str(a[k].dtype)})
            (out/target).write_bytes(new)
            r.update(status='PASS_LITERAL_CENSUS_REPLAY',archive_sha256=pins[mode],script_sha256=sha(source),original_sha256=sha(original),replay_sha256=sha(new))
    save();print(r['status'],mode,flush=True)
except Exception as exc:
    import traceback
    r.update(status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
