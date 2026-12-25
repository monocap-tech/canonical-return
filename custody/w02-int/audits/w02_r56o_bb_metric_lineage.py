"""R5.6o: fresh directed BB carrier metric on the literal frozen 960 carriers.
Re-executes the pinned BI metric enclosure (evaluate_rect) on all carrier pairs at once and
checks that every archived D, Q, K interval consumed by bi_finish contains the fresh interval.
No new spectral solve, Schur step or comparator rebuild.
"""
import hashlib,io,json,os,sys,zipfile,shutil,tempfile,time
from fractions import Fraction as F
from pathlib import Path
import numpy as np
root=Path.cwd();base=root/'custody/w02-int';parts=root/'custody/T1D-archives/parts'
out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True);wit=Path(sys.argv[3]).resolve();wit.mkdir(parents=True,exist_ok=True)
par=sys.argv[2];assert par in ('even','odd');p=int(par=='odd')
S=2**26;G=10**9
r={'status':'INCOMPLETE','parity':par,'scope':'fresh directed BB carrier metric on the literal frozen carriers, compared with the archived metric consumed by bi_finish','promotion':'WITHHELD','standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def hashbytes(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def arc(name,pin,tmp):
    ps=sorted((parts/name).glob('part-*.bin'));assert ps,name
    if len(pin)==40:
        assert len(ps)==1 and blob(ps[0].read_bytes())==pin,name
        return zipfile.ZipFile(ps[0])
    path=Path(tmp)/name
    with path.open('wb') as f:
        for q in ps:
            with q.open('rb') as g:shutil.copyfileobj(g,f)
    with path.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==pin,name
    return zipfile.ZipFile(path)
save()
try:
    # Pins: BI/BD sha256 from R5.4d.4c1 result.json; BA blob and BI checkpoint sha256 as in R5.6n.
    helper,hpin=(('BA','82b22301416f6c99c6682a1b8f5cb3d6ff7ab3bd') if p else ('BD','0fdff945137c129a2b6ef3d57881c56a6d87ba2ceaab45165d33c8dadb16b1e3'))
    bipin='184ea2bf757fd6f85958ac5e8df296c207cf73115e65bb91d6de9686852a8d7c' if p else '649b2ff7d909fa85bb3319489a25d236fb9285fb9c08f42e0f8240ff0e0291e9'
    metric='bb_metric_1.npz' if p else 'bb_metric_0.npz'
    lineage=json.loads((base/'r54d4c1-metric-lineage/result.json').read_text())
    assert lineage['status']=='PASS_METRIC_SOURCE_LINEAGE_RECOVERY'
    assert lineage['archives']['BI']['sha256']=='56917699df9020ceac051300aaf0dc503792f9bc02cd3df49d7fe1dc2573d2a7'
    if not p:assert lineage['archives']['BD']['sha256']==hpin
    wanted=json.loads((base/'r434-bk-replay-preflight/result.json').read_text())['parities'][par]['manifest']
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)/'work';work.mkdir()
        with arc(f'CR-INT-T1D-{helper}-reproducibility.zip',hpin,tmp) as z:
            for f in z.infolist():
                if not f.is_dir() and Path(f.filename).name==f.filename:(work/f.filename).write_bytes(z.read(f))
        ax=(work/'ax_arithmetic.py').read_bytes();assert blob(ax)=='1fe4d33b9cb4664ea9908363727170dd6bbd323c'
        with arc('CR-INT-T1D-BI-reproducibility.zip','56917699df9020ceac051300aaf0dc503792f9bc02cd3df49d7fe1dc2573d2a7',tmp) as z:
            src=z.read(par+'/bi_metric.py');(work/'bi_metric.py').write_bytes(src)
            fin=z.read(par+'/bi_finish.py')
        with arc(f'CR-INT-T1D-BI-{par}-projected-checkpoint.zip',bipin,tmp) as z:
            ids={}
            for name in ('az_carr.npy',metric,'bb_metric_input.npz'):
                b=z.read(name);assert hashbytes(b)==wanted[name]['sha256'],name;ids[name]=hashbytes(b)
                (work/name).write_bytes(b)
        r['sources']={'helper_archive':helper,'ax_arithmetic_blob':blob(ax),'bi_metric_sha256':hashbytes(src),'bi_finish_sha256':hashbytes(fin),'inputs_sha256':ids}
        assert f"np.load('{metric}')".encode() in fin and b"f['Klo'],f['Khi']" in fin
        save()
        os.chdir(work);sys.path.insert(0,str(work))
        import bi_metric as bm
        j=np.load('az_carr.npy',allow_pickle=False)
        old=np.load(metric,allow_pickle=False);eff=np.load('bb_metric_input.npz',allow_pickle=False)
        assert j.dtype==np.int64 and j.shape==(960,) and len(np.unique(j))==960 and np.all(j%2==p) and np.all(j>0)
        assert np.array_equal(old['j'],j) and int(old['scale'])==G and np.array_equal(eff['carr'],j)
        t=time.monotonic();d,q,k=bm.evaluate_rect(j,j);r['elapsed_seconds']=round(time.monotonic()-t,1)
        fresh={};r['blocks']={}
        for name,v in [('D',d),('Q',q),('K',k)]:
            lo=np.maximum(v[0],v[0].T);hi=np.minimum(v[1],v[1].T);assert np.all(lo<=hi)
            alo,ahi=old[name+'lo'],old[name+'hi'];assert alo.shape==ahi.shape==(960,960) and np.all(alo<=ahi)
            assert np.array_equal(alo,alo.T) and np.array_equal(ahi,ahi.T)
            contained=bool(np.all(alo<=lo) and np.all(hi<=ahi))
            fw=(hi-lo).sum(1,dtype=np.int64);aw=(ahi-alo).sum(1,dtype=np.int64)
            r['blocks'][name]={'entries':int(lo.size),'byte_identical':bool(np.array_equal(lo,alo) and np.array_equal(hi,ahi)),
                'entries_differing':int(np.count_nonzero((lo!=alo)|(hi!=ahi))),'archived_contains_fresh':contained,
                'fresh_max_row_width':str(F(int(fw.max()),G)),'archived_max_row_width':str(F(int(aw.max()),G))}
            assert contained,name
            fresh[name+'lo']=lo;fresh[name+'hi']=hi;save()
        # etaK exactly as bi_finish forms it from the archived K, and from the fresh K for comparison.
        def etak(lo,hi):
            assert max(int(np.max(abs(lo))),int(np.max(abs(hi))))*S<2**63
            lo=lo*S//G;hi=-((-hi*S)//G);c=(lo+hi)//2;return c,F(int(np.maximum(c-lo,hi-c).sum(1,dtype=np.int64).max()),S)
        kc,ea=etak(old['Klo'],old['Khi']);_,ef=etak(fresh['Klo'],fresh['Khi'])
        r['etaK_archived']=str(ea);r['etaK_fresh']=str(ef);assert ef<=ea
        np.savez_compressed(wit/f'fresh-metric-{par}.npz',j=j,scale=G,**fresh)
        with (wit/f'fresh-metric-{par}.npz').open('rb') as f:r['fresh_metric_sha256']=hashlib.file_digest(f,'sha256').hexdigest()
        r['status']='PASS_FRESH_BB_METRIC_ENCLOSED_BY_ARCHIVED'
        r['remaining']=['original BB source normalization and remaining dynamic paths','original signed Weil normalization and outer lift/action chain','later exceptional-sector reduction to 202 and Lean']
        save()
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
