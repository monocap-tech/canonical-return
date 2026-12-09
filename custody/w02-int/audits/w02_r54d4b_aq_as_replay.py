"""R5.4d.4b replay complete original AQ census and AS surplus arrays."""
import hashlib,json,os,subprocess,sys,tempfile,zipfile,shutil
from pathlib import Path
from fractions import Fraction as F
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','scope':'original AQ/AS integer producer replay and literal array attachment; analytic comparison remains conditional','standing_conditional_index':202,'sources':{},'arrays':{}}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
save()
try:
    rec=json.loads((root/'custody/w02-int/r54d-input-custody/result.json').read_text())
    src=root/'custody/T1D-archives/parts/CR-INT-T1D-AS-reproducibility.zip'
    parts=sorted(src.glob('part-*.bin'));assert len(parts)==1
    assert sha(parts[0].read_bytes())==rec['archives']['AS']['sha256']
    with tempfile.TemporaryDirectory() as tmp,zipfile.ZipFile(parts[0]) as z:
        w=Path(tmp)
        for n in ('aq_scan.py','as_surplus.py','am_prime.py','am_high.py'):
            b=z.read(n);pin=next(x['sha256'] for x in rec['archives']['AS']['members'] if x['member']==n)
            assert sha(b)==pin;(w/n).write_bytes(b);r['sources'][n]=pin
        manifest={n:h for h,n in (l.split() for l in z.read('array_sha256.txt').decode().splitlines())}
        for n,h in manifest.items():
            b=z.read(n);assert sha(b)==h;(w/('original-'+n)).write_bytes(b)
        # Conservative exact static bounds for the fixed-width array operations.
        D=10**9;R=8192;N=56_000_000;W=10**8
        C=(2*(D+8*R)**2+D-1)//D
        bounds={'phase_product_difference':2*(D+8*R)**2,'weighted_phase_product':2*D*C,'partial_sum':25*C+24,'sum_with_slack':53*D,'log_lookup_index':1024*N,'gamma_grid':155*D,'deficit_or_surplus_numerator':906*D}
        assert all(0<x<2**63 for x in bounds.values())
        r['static_range_bounds']=bounds
        r['range_note']='Gamma bound uses 0<log(2)<1, 0<=logtab<D, k<=25 and -4<constant<129; AS final alpha multiplication uses Python int. Bounds conditional on AQ source constants and phase-table component assertions.'
        env=os.environ.copy();env.update(OPENBLAS_NUM_THREADS='1',PYTHONUNBUFFERED='1')
        for script,n,keys,counts in [('aq_scan.py','aq_deficits.npz',('j0','j1','b0','b1'),(4628,4691)),('as_surplus.py','as_surplus.npz',('j0','j1','a0','a1'),(12560,12751))]:
            r['status']='RUNNING_'+script;save()
            with (out/(script+'.log')).open('w') as log:
                subprocess.run([sys.executable,script],cwd=w,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
            actual=sha((w/n).read_bytes())
            with np.load(w/n,allow_pickle=False) as a,np.load(w/('original-'+n),allow_pickle=False) as b:
                assert set(a.files)==set(b.files)==set(keys)
                fields={k:{'literal_match':bool(np.array_equal(a[k],b[k])) and a[k].dtype==b[k].dtype,'count':a[k].size} for k in keys}
                assert all(v['literal_match'] for v in fields.values())
                for p,c in enumerate(counts):
                    j=a[f'j{p}'];v=a[('b' if script=='aq_scan.py' else 'a')+str(p)]
                    assert j.size==v.size==c and j.dtype==v.dtype==np.int64
                    assert np.all(j>=1024) and np.all(j<N) and np.all(j%2==p) and len(np.unique(j))==c
                    assert np.all(v>0) and np.all(v<(100*W if script=='aq_scan.py' else W))
            r['arrays'][n]={'historical_sha256':manifest[n],'actual_sha256':actual,'byte_identity':actual==manifest[n],'fields':fields}
            shutil.copyfile(w/n,out/n);save()
        with np.load(w/'aq_deficits.npz',allow_pickle=False) as a,np.load(w/'as_surplus.npz',allow_pickle=False) as b:
            assert all(not np.intersect1d(a[f'j{p}'],b[f'j{p}']).size for p in (0,1))
        r['deficit_surplus_disjoint']='PASS';r['scanned_integer_frequencies']=N-1024
        r['status']='PASS_LITERAL_AQ_AS_REPLAY';save()
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
