"""Authenticate actual R5.3b source variants and certify AZ Gram integer ranges.
No dense Gram construction or spectral solve. Arithmetic bounds use Python ints.
"""
import hashlib,io,json,sys,zipfile,subprocess,ast
from pathlib import Path
from math import isqrt
import numpy as np
base=Path('custody/w02-int');out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
inv=json.loads((base/'r56a-acceptance-inventory/result.json').read_text())
assert inv['status']=='PASS_STATIC_INVENTORY_WITH_OPEN_REACHABILITY'
r={'status':'INCOMPLETE','scope':'actual R5.3b source-variant reconciliation and AZ prepare/Gram fixed-width range proof on literal input arrays; no runtime or theorem certification','standing_conditional_index':202,'parities':{}}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest()
def gitread(c,p):return subprocess.check_output(['git','show',c+':'+str(p)])
def ceil(a,b):return -((-a)//b)
pins={'even':('a1c316f3a57487cb5ebbc9c583cf4b1a0667beab','209065d2bd89bb84162e19d76a269b8e64e45f2a',5080,12619,281),'odd':('cfb0af4b9f2727c12dd8824091c466266b4ddae5','0b8582b32d40efcef2e7bd040528b2e534bfdbbd',5143,12811,245)}
save()
try:
    byhash={x['sha256']:x for x in inv['files']}
    bb=Path('custody/T1D-archives/parts/CR-INT-T1D-BB-reproducibility.zip')
    parts=sorted(bb.glob('part-*.bin'));assert len(parts)==1
    assert sha(parts[0].read_bytes())=='1eacae8ceb00d4c70144e1988b7dee18b3f771c7ba844f9ec960895286c0aaaa'
    expected={'aq_deficits.npz':'7f3e9054939bba17e97e220b3f3c4a6e1e2cfc24815d6a99127dc9e50120c659','as_surplus.npz':'28dc01f5b76cf7cc5be25ebd2069c86fc71c69ed1bb5d9e81c06fc5933ab2488','aw_low_bounds.npz':'415936696473c3a29d4a8ed6b74ad3b631623b77ce59f1de61d26b277d69d54e'}
    data={}
    with zipfile.ZipFile(parts[0]) as z:
        for n,h in expected.items():
            b=z.read(n);assert sha(b)==h
            with np.load(io.BytesIO(b),allow_pickle=False) as a:
                data[n]={k:a[k] for k in a.files}
    r['input_sha256']=expected
    D=10**9;R=W=10**8;S=2**26;KU=636619773;L=2**63
    def ints(a):
        assert a.ndim==1 and a.dtype==np.int64
        return list(map(int,a))
    low=ints(data['aw_low_bounds.npz']['d']);assert len(low)==1024
    assert max(2*abs(v)+W for v in low)<L
    r['low_prefilter_absolute_bound']=max(2*abs(v)+W for v in low)
    for par,(commit,pin,m,n,dots) in pins.items():
        p=int(par=='odd');path=base/'r53b-exact-comparator'/par
        if subprocess.run(['git','cat-file','-e',commit+'^{commit}'],capture_output=True).returncode:
            subprocess.run(['git','fetch','--no-tags','--depth=1','origin',commit],check=True)
        raw=gitread(commit,path/'result.json');assert blob(raw)==pin
        rec=json.loads(raw);assert rec['status']=='PASS_INTEGER_FROZEN_COMPLEMENT_REPLAY' and rec['integer_dot_count']==dots
        sources={**rec['source_hashes'],**rec['integer_product_source_hashes']}
        a={'receipt_commit':commit,'receipt_blob':pin,'commands':rec['commands'],'integer_dots':dots,'source_matches':{},'range_bounds':{}}
        r['parities'][par]=a
        for name,h in sources.items():
            if h in byhash:
                q=byhash[h];b=Path(q['path']).read_bytes();assert sha(b)==h and blob(b)==q['blob']
                loc=q['path'];kind='original_inventory'
            else:
                b=gitread(commit,path/name);assert sha(b)==h
                loc=str(path/name);kind='adapted_native_source'
            ast.parse(b,filename=name)
            a['source_matches'][name]={'sha256':h,'blob':blob(b),'path':loc,'kind':kind}
        assert len(sources)==14 and sum(v['kind']=='adapted_native_source' for v in a['source_matches'].values())==4
        # Reproduce only exact scalar input selection, with arbitrary-precision integers.
        q=data['aq_deficits.npz'];s=data['as_surplus.npz']
        hj,hw=ints(q[f'j{p}']),ints(q[f'b{p}'])
        hk,ha=ints(s[f'j{p}']),ints(s[f'a{p}'])
        lj=[i for i in range(2-p,1024,2) if 2*low[i]<W]
        lk=[i for i in range(2-p,1024,2) if 2*low[i]>W]
        j=lj+hj;k=lk+hk
        w=[W-2*low[i] for i in lj]+hw
        al=[(2*low[i]-W)*W//(2*low[i]) for i in lk]+ha
        assert len(j)==len(w)==m and len(k)==len(al)==n
        assert j==sorted(set(j)) and k==sorted(set(k)) and not set(j)&set(k)
        assert all(0<i<56_000_000 and i%2==p for i in j+k)
        assert 0<min(w)<=max(w)<50*W and 0<min(al)<=max(al) and 24*max(al)<23*W
        rr=[isqrt(x*R*R//W) for x in w];ss=[isqrt(x*R*R//W) for x in al]
        assert all(v*v*W<=x*R*R<(v+1)**2*W for x,v in zip(w+al,rr+ss))
        # Any nonzero same-parity sum/difference has abs>=2. Diagonal gets D/2.
        trig=max(2*ceil(KU,2),D//2+ceil(KU,2));assert trig<D
        for label,x,y,u,v in [('M',j,j,rr,rr),('C',k,j,ss,rr),('H',k,k,ss,ss)]:
            prod=(max(u)+1)*(max(v)+1);pu=ceil(prod,R)
            endpoint=ceil(trig*pu,R)
            grid=ceil(endpoint*S,D)+(S if label=='H' else 0)
            bounds={'label_sum_difference':max(x)+max(y),'root_product':prod,'ceildiv_negation':prod,'unscaled_weighted_endpoint':trig*pu,'scaled_endpoint_product':endpoint*S,'diagonal_product':W*S,'grid_endpoint':grid,'midpoint_sum':2*grid,'error_difference':2*grid,'row_or_column_error_sum':255*max(len(x),len(y))}
            assert all(0<=v<L for v in bounds.values())
            # int32 center and uint8 error storage separately guarded for each entry
            # by the original kernel; these bounds exclude overflow before that check.
            a['range_bounds'][label]=bounds
        a['input_counts']={'deficit':m,'surplus':n,'max_deficit_weight':max(w),'max_surplus_weight':max(al)}
        a['storage_contract']='original per-entry int32 midpoint / uint8 radius assertions; reduction <=255*max_dimension'
        a['excluded_prefixes']='AU after counts=[] import sys and AR after counts=[] are not executed by AZ imports'
        save()
    r['status']='PASS_EXECUTED_SOURCE_AND_AZ_RANGE_AUDIT'
    r['remaining']=['Full dynamic helper closure outside R5.3b, AX/BI non-dot fixed-width accumulation, independent analytical and runtime verification, Lean.']
    save()
except Exception as e:r.update(status='FAILED',error=repr(e));save();raise
