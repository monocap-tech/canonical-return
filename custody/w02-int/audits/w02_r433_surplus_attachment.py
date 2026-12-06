"""R4.33 original surplus census attachment, exact subset and coefficient domination.
The inherited AQ/AS/AW frequency enclosures are not regenerated.
"""
import hashlib,io,json,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p,h,git=False):
    b=p.read_bytes();assert (blob(b) if git else sha(b))==h,p;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
r={'status':'INCOMPLETE','scope':'original historical surplus census and exact weight domination; no original frequency scan regeneration','standing_conditional_index':203,'candidate_conditional_index':202,'promotion':'WITHHELD'}
save()
try:
    prev=json.loads(read(root/'custody/w02-int/r432-analytic-contract/result.json','9bf50492ffc93f91bbef26e0ceba394f47dc1297',True))
    assert prev['status']=='PASS_ARCHIVED_BK_THRESHOLDS'
    archives={}
    for st,n,pin in [('AQ',114738,'c9fe0317fe09bb25b92736310772e9026a6a492f'),('AS',223091,'a0bd62b4e484cf43fe78afdfc2cc7ef88a067b37'),('AW',248937,'e07096f41308fedfae6d9fc5f485e48d59c66065')]:
        p=root/'custody/T1D-archives/parts'/f'CR-INT-T1D-{st}-reproducibility.zip'
        parts=sorted(p.glob('part-*.bin'));assert len(parts)==1
        raw=read(parts[0],pin,True);assert len(raw)==n
        z=zipfile.ZipFile(io.BytesIO(raw));assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
        archives[st]=z
        r.setdefault('archive_pins',{})[st]={'blob':pin,'sha256':sha(raw),'bytes':n}
    aq,az,aw=(archives[k] for k in ('AQ','AS','AW'))
    assert aq.read('aq_deficits.npz')==az.read('aq_deficits.npz')==aw.read('aq_deficits.npz')
    high=az.read('as_surplus.npz');assert high==aw.read('as_surplus.npz')
    assert sha(high)=='28dc01f5b76cf7cc5be25ebd2069c86fc71c69ed1bb5d9e81c06fc5933ab2488'
    low=aw.read('aw_low_bounds.npz');assert sha(low)=='415936696473c3a29d4a8ed6b74ad3b631623b77ce59f1de61d26b277d69d54e'
    h=npz(high);l=npz(low)['d'];good=npz(aw.read('av_low_release.npz'))
    assert l.shape==(1024,) and np.issubdtype(l.dtype,np.signedinteger)
    W=10**8; t=W//2
    results={}
    for name,p,nh,nl,nr,rp in [('even',0,12560,59,1890,'bda3b374da5258668f4403f12729810332812c24f6275c691c4e6c1a76427e3d'),('odd',1,12751,60,1882,'c11d51ae60751ca7825a0c2f6623f4ea6d0b1a88499de27bdb59c2c18adb41fd')]:
        j,a=h[f'j{p}'],h[f'a{p}']
        assert j.shape==a.shape==(nh,) and np.issubdtype(j.dtype,np.integer) and np.issubdtype(a.dtype,np.integer)
        assert len(set(map(int,j)))==nh and np.all(j>=1024) and np.all(j<56000000) and np.all(j%2==p) and np.all((a>0)&(a<W))
        lowj=[i for i in range(1,1024) if i%2==p and int(l[i])>t]
        assert len(lowj)==nl and set(lowj)==set(map(int,good[f'j{p}']))
        # AW restores alpha=floor(W*(d_lo-t)/d_lo) using the archived downward grid.
        lowa=[(int(l[i])-t)*W//int(l[i]) for i in lowj]
        assert all(0<v<W for v in lowa)
        census=dict(zip(map(int,j),map(int,a)));assert not set(census).intersection(lowj)
        census.update(zip(lowj,lowa));assert len(census)==nh+nl
        ev=root/(name+'-receiver')/'custody/w02-int'/('r423-even-receiver' if p==0 else 'r33a-receiver')
        v=npz(read(ev/'receiver.npz',rp))
        sj,sw=v['surplus_indices'],v['surplus_weights']
        assert sj.shape==sw.shape==(nr,) and len(set(map(int,sj)))==nr and np.all((sw>0)&(sw<W))
        assert np.all(sj%2==p) and not np.intersect1d(sj,v['trig_indices']).size
        missing=[];excess=[];rows=[]
        for k,w in zip(map(int,sj),map(int,sw)):
            if k not in census:missing.append(k);continue
            c=census[k]
            if w>c:excess.append({'index':k,'receiver':w,'certified':c})
            rows.append((k,w,c,c-w))
        eq=sum(w==c for k,w,c,d in rows);lt=sum(w<c for k,w,c,d in rows)
        results[name]={'historical_high':nh,'historical_low':nl,'retained':nr,'retained_low':sum(int(x)<1024 for x in sj),'exact_matches':eq,'strictly_smaller_weights':lt,'missing':missing,'excess':excess,'minimum_weight_slack_grid':min((d for k,w,c,d in rows),default=None)}
        r['parities']=results;save()
        np.savez_compressed(out/f'{name}-surplus-attachment.npz',rows=np.array(rows,dtype=np.int64),columns=np.array(['index','receiver_weight','historical_weight','slack']),scale=W)
    passed=all(not x['missing'] and not x['excess'] and x['exact_matches']+x['strictly_smaller_weights']==x['retained'] for x in results.values())
    r.update(status='PASS_SURPLUS_ATTACHMENT' if passed else 'STOP_SURPLUS_MISMATCH',historical_high_sha256=sha(high),historical_low_sha256=sha(low),
        output_sha256={p.name:sha(p.read_bytes()) for p in out.glob('*-surplus-attachment.npz')},
        mathematical_implication='D_retained<=D_full by monotonicity of alpha/(1-alpha) on [0,1), subject to inherited original census correctness' if passed else 'no attachment; inspect mismatches before further use',
        remaining=['full BI/BJ/BK comparator replay or independent acceptance','original normalized lift/corrector and directed action/tail chain','signed source identity and form/core review'])
    save();print(json.dumps(r,indent=2),flush=True)
    assert passed
except Exception as exc:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
