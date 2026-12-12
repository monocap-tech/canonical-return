"""R5.4d.4c2: replay directed symmetric metric refinement on the frozen carrier ordering."""
import hashlib,json,os,subprocess,sys,tempfile,zipfile,shutil
from pathlib import Path
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True)
par=sys.argv[2];assert par in ('even','odd');p=int(par=='odd')
ar=root/'custody/T1D-archives/parts'
rec=json.loads((root/'custody/w02-int/r54d-input-custody/result.json').read_text())
pr=json.loads((root/'custody/w02-int/r54d3-projected-reconciliation/result.json').read_text())
r={'status':'INCOMPLETE','parity':par,'scope':'guarded historical hull/intersection replay; no new spectral or Lean acceptance','standing_conditional_index':202,'sources':{},'fields':{}}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def digest(f):
    h=hashlib.sha256()
    for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()
def replace(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)
guard='''\ndef _bound(x):
    return max(abs(int(np.min(x))),abs(int(np.max(x))))
def _check(*xs):
    assert sum(_bound(x) for x in xs)<2**63
def _product(x,y):
    assert _bound(x)*_bound(y)<2**63
def _rows(x):
    assert _bound(x)*x.shape[-1]<2**63
'''
save()
try:
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)
        parts=sorted((ar/'CR-INT-T1D-BB-reproducibility.zip').glob('part-*.bin'))
        assert len(parts)==1 and sha(parts[0].read_bytes())==rec['archives']['BB']['sha256']
        with zipfile.ZipFile(parts[0]) as z:
            for n in ('bb_metric.py','ax_arithmetic.py','aq_scan.py','am_prime.py','am_high.py'):
                b=z.read(n);pin=next(x['sha256'] for x in rec['archives']['BB']['members'] if x['member']==n)
                assert sha(b)==pin;(w/n).write_bytes(b);r['sources'][n]=pin
        a=pr['archives'][f'BI-{par}-projected-checkpoint'];members={x['member']:x['sha256'] for x in a['members']}
        n=f'bb_metric_{p}.npz'
        with tempfile.TemporaryFile() as f:
            for part in sorted((ar/f'CR-INT-T1D-BI-{par}-projected-checkpoint.zip').glob('part-*.bin')):
                with part.open('rb') as src:shutil.copyfileobj(src,f)
            f.seek(0);assert digest(f)==a['sha256'];f.seek(0)
            with zipfile.ZipFile(f) as z:
                for name,dst in [('az_carr.npy','az_carr.npy'),(n,'original.npz')]:
                    with z.open(name) as src,(w/dst).open('wb') as dstf:shutil.copyfileobj(src,dstf)
                    with (w/dst).open('rb') as src:assert digest(src)==members[name]
        r['original_metric_sha256']=members[n];r['carrier_sha256']=members['az_carr.npy']
        j=np.load(w/'az_carr.npy',allow_pickle=False);assert j.dtype==np.int64 and j.shape==(960,) and len(np.unique(j))==960 and np.all(j>0) and np.all(j%2==p) and 2*int(j.max())<56_000_000
        # Keep original source identities and archive a reproducible guard-only derivative.
        s=(w/'bb_metric.py').read_text()
        s=replace(s,'G=10**9','G=10**9'+guard)
        s=replace(s,'def add(a,b):return a[0]+b[0],a[1]+b[1]','def add(a,b):\n    _check(a[0],b[0]);_check(a[1],b[1]);return a[0]+b[0],a[1]+b[1]')
        s=replace(s,'def neg(a):return -a[1],-a[0]','def neg(a):\n    _check(a[0]);_check(a[1]);return -a[1],-a[0]')
        s=replace(s,'assert np.max(abs(a))<64*G and np.max(abs(b))<64*G','assert _bound(a)<64*G and _bound(b)<64*G\n    assert (64*64+128+1)*G<2**63 and G*G<2**63')
        s=replace(s,'return int(np.min(np.diag(lo)-ab.sum(1,dtype=np.int64)))','_rows(ab);_check(np.diag(lo),ab.sum(1,dtype=np.int64))\n    return int(np.min(np.diag(lo)-ab.sum(1,dtype=np.int64)))')
        s=replace(s,'def rowupper(a):return int','def rowupper(a):\n    _rows(a[0]);_rows(a[1]);return int')
        # Guard rowupper using the larger endpoint maximum (individual guards suffice).
        s=replace(s,'assert np.all(D[0]*S<=(d+e)*G)','_product(D[0],S);_product(D[1],S);_check(d,e);_product(d+e,G);_product(d-e,G)\n    _check(K[1],K[0]);_rows(K[1]-K[0])\n    assert np.all(D[0]*S<=(d+e)*G)')
        s=replace(s,'phase[n]=ar.phases(n,ids);a,b=','phase[n]=ar.phases(n,ids);assert all(_bound(x)<=G+4 for x in phase[n]);a,b=')
        # The original square stage takes hull(D), hull(Q), then K. Later stages
        # compute K on raw directed entries before intersecting with transposes.
        oldline='D,Q=sym(D),sym(Q);K=add(scale(D,F(1,21)),scale(Q,F(8,35)))'
        newlines='''rawD,rawQ=D,Q
    rawK=add(scale(rawD,F(1,21)),scale(rawQ,F(8,35)))
    D,Q=sym(D),sym(Q);K=add(scale(D,F(1,21)),scale(Q,F(8,35)))
    base=640 if p else 832
    def refine(hull,raw):
        lo=np.maximum(raw[0],raw[0].T);hi=np.minimum(raw[1],raw[1].T)
        lo[:base,:base]=hull[0][:base,:base];hi[:base,:base]=hull[1][:base,:base]
        assert np.all(lo<=hi) and np.array_equal(lo,lo.T) and np.array_equal(hi,hi.T)
        return lo,hi
    D,Q,K=refine(D,rawD),refine(Q,rawQ),refine(K,rawK)'''
        s=replace(s,oldline,newlines)
        compile(s,'bb_metric_guarded.py','exec')
        (w/'bb_metric.py').write_text(s);(out/'bb_metric_guarded.py').write_text(s)
        r['historical_base_dimension']=640 if p else 832
        r['refinement']='hull on original square prefix; intersect raw directional D/Q/K with transpose elsewhere; K computed before intersection on incremental blocks'
        s=(w/'ax_arithmetic.py').read_text()
        s=replace(s,'SAX=2**25','SAX=2**25'+guard)
        s=replace(s,'assert int(max(np.max(abs(lo)),np.max(abs(hi))))*int(max(np.max(abs(a)),np.max(abs(b))))<2**63','assert max(_bound(lo),_bound(hi))*max(_bound(a),_bound(b))<2**63')
        s=replace(s,'l,u=mul(l,u,np.array(wl),np.array(wh));lo+=l;hi+=u','l,u=mul(l,u,np.array(wl),np.array(wh));_check(lo,l);_check(hi,u);lo+=l;hi+=u')
        s=replace(s,'l=l*399//50;h=ci(h*399,50)','_product(l,399);_product(h,399);l=l*399//50;h=ci(h*399,50)')
        s=replace(s,'al,ah=signed_interval(j,k,p);l=(l-ah)//4;h=ci(h-al,4)','al,ah=signed_interval(j,k,p);_check(l,ah);_check(h,al);l=(l-ah)//4;h=ci(h-al,4)')
        s=replace(s,'assert int(np.max(abs(a)))<100*G and int(np.max(abs(b)))<100*G','assert _bound(a)<100*G and _bound(b)<100*G\n        assert (100*100+200+1)*G<2**63 and G*G<2**63')
        s=replace(s,'lo=l*SAX//G;hi=ci(h*SAX,G);mid=(lo+hi)//2','lo=l*SAX//G;hi=ci(h*SAX,G);_check(lo,hi);mid=(lo+hi)//2\n    _check(mid,lo);_check(hi,mid)')
        compile(s,'ax_arithmetic_guarded.py','exec')
        (w/'ax_arithmetic.py').write_text(s);(out/'ax_arithmetic_guarded.py').write_text(s)
        r['guarded_source_sha256']={n:sha((w/n).read_bytes()) for n in ('bb_metric.py','ax_arithmetic.py')};save()
        env=os.environ.copy();env.update(OPENBLAS_NUM_THREADS='1',PYTHONUNBUFFERED='1')
        with (out/'replay.log').open('w') as log:
            subprocess.run([sys.executable,'bb_metric.py','az_carr.npy'],cwd=w,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
        with (w/n).open('rb') as f:r['replayed_sha256']=digest(f)
        with np.load(w/'original.npz',allow_pickle=False) as old,np.load(w/n,allow_pickle=False) as new:
            assert set(old.files)==set(new.files)=={'j','Dlo','Dhi','Qlo','Qhi','Klo','Khi','scale'}
            assert np.array_equal(old['j'],j) and np.array_equal(new['j'],j) and int(old['scale'])==int(new['scale'])==10**9
            for k in ('D','Q','K'):
                lo,hi=old[k+'lo'],old[k+'hi'];l,h=new[k+'lo'],new[k+'hi']
                assert lo.shape==hi.shape==l.shape==h.shape==(960,960) and all(x.dtype==np.int64 for x in (lo,hi,l,h))
                assert np.all(lo<=hi) and np.all(l<=h)
                r['fields'][k]={'literal':bool(np.array_equal(lo,l) and np.array_equal(hi,h)),'old_contains_new':int(np.count_nonzero((lo<=l)&(h<=hi))),'overlap':int(np.count_nonzero((lo<=h)&(l<=hi))),'entries':lo.size}
            r['all_original_enclosures_contain_replay']=all(v['old_contains_new']==v['entries'] for v in r['fields'].values())
        r['all_fields_literal']=all(v['literal'] for v in r['fields'].values())
        r['status']='PASS_LITERAL_HISTORICAL_METRIC_REFINEMENT' if r['all_fields_literal'] else 'STOP_METRIC_ATTACHMENT'
        save()
        assert r['all_fields_literal']
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
