"""R5.6k: pinned AQ/AS/AW finite source-array replay and range attachment.
No dense matrix rebuild. The physical source normalization remains a hypothesis.
"""
import hashlib,json,os,subprocess,sys,tempfile,zipfile,io
from pathlib import Path
from fractions import Fraction as F
import numpy as np
root=Path.cwd();base=root/'custody/w02-int';out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','scope':'conditional source lower comparison, exact finite AQ/AS/AW replay and literal-array equality','promotion':'WITHHELD','standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def ceil(a,b):return -((-a)//b)
def safe(x):assert 0<=x<2**63,x;return x
def absmax(a):return max(-int(a.min()),int(a.max()))
save()
try:
    parent=(base/'r56j-variational-attachment/result.json').read_bytes()
    assert blob(parent)=='96e2fb720388c29ea75b9ca8efb3a0997c219921'
    assert json.loads(parent)['status']=='PASS_CONDITIONAL_VARIATIONAL_IDENTITIES_AND_SCALAR_LEDGER'
    prev=json.loads((base/'r56b-executed-source-range/result.json').read_text())
    assert prev['status']=='PASS_EXECUTED_SOURCE_AND_AZ_RANGE_AUDIT'
    expected=prev['input_sha256']
    assert set(expected)=={'aq_deficits.npz','as_surplus.npz','aw_low_bounds.npz'}
    srcpins={'aq_scan.py':'3fb25ac434407a7b93d5c64117ca96ac8b9e916498e420ad1c517656778e1aad','am_prime.py':'69e634c770c40f4182294db823954795e50833374558582596b2cc5ab313d0e9','am_high.py':'a3053c0873b5aba479e37dc9061e7ad32f8a345bd0aa958a49790a6ac9ba7f93','aw_low.py':'def95fd8f5ccd4e54e4777bd9bb5b7859cdc2ac1c718f5ff86fbe54d7263ebb7','as_surplus.py':'06ff832b2b9cd6936b3b4a810f7e99eb2e45c2b9f3028003cd38f800f4f26c7a'}
    parts=sorted((root/'custody/T1D-archives/parts/CR-INT-T1D-BB-reproducibility.zip').glob('part-*.bin'))
    assert len(parts)==1 and sha(parts[0].read_bytes())=='1eacae8ceb00d4c70144e1988b7dee18b3f771c7ba844f9ec960895286c0aaaa'
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp);old={}
        with zipfile.ZipFile(parts[0]) as z:
            for name,pin in srcpins.items():
                if name=='as_surplus.py':raw=(base/'r54d-input-custody/sources/AS'/name).read_bytes()
                else:raw=z.read(name)
                assert sha(raw)==pin,name
                (work/name).write_bytes(raw)
            for name,pin in expected.items():
                raw=z.read(name);assert sha(raw)==pin,name
                with np.load(io.BytesIO(raw),allow_pickle=False) as f:old[name]={k:f[k].copy() for k in f.files}
        r['authenticated_sources']=srcpins;r['literal_input_sha256']=expected
        # Execute only the authenticated prelude first, capture actual scalar
        # constants and table ranges, then verify sufficient full-scan bounds.
        prelude="""from pathlib import Path
import json
s=Path('aq_scan.py').read_text()
exec(s[:s.index('# t=1/2. Exact upper normalized deficit')])
def am(a):return max(-int(a.min()),int(a.max()))
print('R56K_SCALAR '+json.dumps(dict(D=D,R=R,N=N,weights=list(map(int,weights)),table_abs=max(am(a) for t in tables for a in t),logtab_abs=am(logtab),logtab_len=len(logtab),l2=int(l2),cgrid=int(cgrid),slack=int(slack),threshold=str(threshold),tail_floor=str(g.logq(F(N))[0]+constant),logtab_dtype=str(logtab.dtype))))
"""
        (work/'range_prelude.py').write_text(prelude)
        def run(name,log):
            r['status']='RUNNING_'+name;save()
            env=os.environ.copy();env.update(OPENBLAS_NUM_THREADS='1',PYTHONUNBUFFERED='1')
            with (out/log).open('w') as f:
                proc=subprocess.Popen([sys.executable,name],cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1)
                for line in proc.stdout:
                    f.write(line);f.flush();print(line,end='',flush=True)
                assert proc.wait()==0,name
        run('range_prelude.py','range_prelude.log')
        scalars=[json.loads(x[len('R56K_SCALAR '):]) for x in (out/'range_prelude.log').read_text().splitlines() if x.startswith('R56K_SCALAR ')]
        assert len(scalars)==1
        a=scalars[0];D,R,N=a['D'],a['R'],a['N']
        assert (D,R,N)==(10**9,8192,56_000_000) and a['logtab_dtype']=='int64' and a['logtab_len']==1024
        assert len(a['weights'])==24 and all(0<w<2*D for w in a['weights']) and sum(a['weights'])<25*D
        assert 0<a['table_abs']<=D+8*R and N//R<R
        assert F(a['tail_floor'])>F(a['threshold'])
        tbl=D+8*R
        pair=safe(2*tbl**2);phase=ceil(pair,D)
        wp=safe(max(a['weights'])*phase)
        val=safe(sum(ceil(w*phase,D) for w in a['weights']))
        va=safe(val+abs(a['slack']))
        logidx=safe(N*1024)
        gam=safe(N.bit_length()*abs(a['l2'])+a['logtab_abs']+abs(a['cgrid']))
        fixed=int(3*F(399,50)*D+5*F(1,2)*D)
        df=safe(2*va+fixed+5*gam+24)
        # AW direct table and low rational digamma floor. Since j<1024,
        # x<256, 32 terms each <=4 and log(1+(x/t)^2)<5, the
        # low floor magnitude is <1000 on its 1e8 grid.
        aw=safe(sum(ceil(w*tbl,D) for w in a['weights'])+abs(a['slack']))
        lowcap=safe(1000*10**8)
        r['range_contracts']={'table_product_difference':pair,'phase_abs_after_floor':phase,'weight_product':wp,'prime_accumulation':val,'prime_upper_with_slack':va,'dyadic_log_index_numerator':logidx,'Gamma_grid_abs':gam,'AQ_deficit_or_AS_numerator_abs':df,'AW_prime_upper_abs':aw,'AW_low_grid_abs_cap':lowcap,'tail_floor':a['tail_floor'],'tail_threshold':a['threshold']}
        save()
        # These are the complete original finite scan and the exact selected
        # surplus/low census builders, not the earlier downstream Gram replay.
        for name,log in [('aq_scan.py','aq_scan.log'),('as_surplus.py','as_surplus.log'),('aw_low.py','aw_low.log')]:run(name,log)
        regenerated={};r['array_equality']={}
        for name,orig in old.items():
            with np.load(work/name,allow_pickle=False) as f:
                assert set(f.files)==set(orig)
                q={k:f[k].copy() for k in f.files}
                for k,v in q.items():assert v.dtype==orig[k].dtype==np.int64 and v.shape==orig[k].shape and np.array_equal(v,orig[k]),(name,k)
                regenerated[name]=q
            r['array_equality'][name]={'fields':list(q),'entries':sum(v.size for v in q.values()),'equality':'PASS','replay_sha256':sha((work/name).read_bytes()),'archived_sha256':expected[name]}
            # Retain the small regenerated arrays, not just their digests.
            (out/name).write_bytes((work/name).read_bytes())
        low=list(map(int,regenerated['aw_low_bounds.npz']['d']));assert len(low)==1024 and max(map(abs,low))<lowcap
        aq=regenerated['aq_deficits.npz'];as_=regenerated['as_surplus.npz'];W=10**8
        r['parities']={}
        for p,par in [(0,'even'),(1,'odd')]:
            hj,hw=map(lambda k:list(map(int,aq[k])),(f'j{p}',f'b{p}'))
            hk,ha=map(lambda k:list(map(int,as_[k])),(f'j{p}',f'a{p}'))
            lj=[i for i in range(2-p,1024,2) if 2*low[i]<W]
            lk=[i for i in range(2-p,1024,2) if 2*low[i]>W]
            j=lj+hj;k=lk+hk
            w=[W-2*low[i] for i in lj]+hw
            al=[(2*low[i]-W)*W//(2*low[i]) for i in lk]+ha
            assert j==sorted(set(j)) and k==sorted(set(k)) and not set(j)&set(k)
            assert all(0<i<N and i%2==p for i in j+k)
            assert all(0<b<50*W for b in w) and all(0<b<W and 24*b<23*W for b in al)
            for i,a in zip(lk,al):assert F(1,2)/(1-F(a,W))<=F(low[i],W)
            counts={'deficit':len(j),'surplus':len(k),'max_deficit_weight':max(w),'max_surplus_weight':max(al)}
            assert counts==prev['parities'][par]['input_counts']
            r['parities'][par]={'high_deficit':len(hj),'high_surplus':len(hk),'low_deficit':len(lj),'low_surplus':len(lk),**counts}
        assert low[0]<W//2
        r['even_constant']={'low_floor':str(F(low[0],W)),'normalized_deficit':str(1-2*F(low[0],W)),'pole_archive_attachment':'OPEN'}
        r['finite_high_modes_replayed']=N-1024
        r['status']='PASS_CONDITIONAL_SOURCE_ARRAY_REPLAY_AND_PARTITION'
        r['remaining']=['original signed Weil source normalization and outer lift/action-chain attachment','independent pole pairing and literal constant attachment','remaining dynamic arithmetic and metric lineage','later exceptional reduction 240 to 202 and Lean']
        save()
except Exception as e:r.update(status='FAILED',error=repr(e));save();raise
