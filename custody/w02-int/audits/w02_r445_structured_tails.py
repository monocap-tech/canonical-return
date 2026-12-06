"""R4.45a: replay all structured tail bounds on already reconstructed literal coefficients.
Uses inherited BO/BQ signed tail lemma; finite action remains separate.
"""
import hashlib,io,json,sys,subprocess,tempfile,zipfile
from pathlib import Path
from fractions import Fraction as F
import numpy as np
sys.set_int_max_str_digits(0)
root=Path.cwd();out=Path(sys.argv[1]).resolve();p=sys.argv[2];assert p in ('even','odd');out.mkdir(parents=True,exist_ok=True)
N=16384 if p=='even' else 65536
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def git(ref,path):return subprocess.check_output(['git','show',ref+':'+path])
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as q:return {k:q[k] for k in q.files}
def rat(a):return F(str(a))
r={'status':'INCOMPLETE','parity':p,'cutoff':N,'promotion':'WITHHELD','records':[],'blocks':[],'scope':'directed structured-tail replay under inherited BO/BQ source lemma; finite action and analytic identity remain open'}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
save()
try:
    bo_raw=b''.join(q.read_bytes() for q in sorted((root/'custody/T1D-archives/parts/CR-INT-T1D-BO-reproducibility.zip').glob('part-*.bin')))
    assert sha(bo_raw)=='de9ed042d12afda71513b8110d0cf10cab84451e20aa4e7546d9dde2dfb54fb4'
    z=zipfile.ZipFile(io.BytesIO(bo_raw));pref='cr_int_t1d_bo/'
    source=(root/'custody/ee/generated/sources/cr_int_t1d_bq/bq_tail.py').read_bytes()
    headsource=(root/'custody/ef/generated/head-sources/BO/cr_int_t1d_bo/bo_tail.py').read_bytes()
    assert blob(source)=='87a00b74d45bab80d9dc66bbfac5361198b77bf4' and blob(headsource)=='b24287917180e2ca16bf6469c2c4719d552a6096'
    energy=z.read(pref+'bn_energy.py');assert sha(energy)=='11f2e6aadec7f1997366b50a081bd49e80a4f368b478c41bbec740d629190efa'
    # Exact original terminal budgets.
    if p=='even':
        raw=git('3a3b96344b7f63c4996e7d31e52c193f31ee02dd','custody/w02-int/r421-even-energy/expanded-action.npz')
        assert sha(raw)=='b0d7c5dd087297428d0c6f07cfddbc030601ce45e0e76f057a1c988429ca875b' or sha(raw)==json.loads(git('3a3b96344b7f63c4996e7d31e52c193f31ee02dd','custody/w02-int/r421-even-energy/result.json'))['action_sha256']
        a=npz(raw);assert np.array_equal(a['blocks'],[[0,121],[121,169],[169,185],[185,201],[201,217],[217,233],[233,249]])
        bounds=[(int(lo),int(hi),rat(t)) for (lo,hi),t in zip(a['blocks'],a['tail_squared'])];d=121
    else:
        eraw=git('07bf6e185d81561bea8502e33b3773519b3b8f0e','custody/en/generated/extension.json');assert blob(eraw)=='01080b530635d5fd281ebec3bf6969c931462d74'
        a=json.loads(eraw);assert a['cutoff']==N and a['physical_columns']==368;d=119
        bounds=[(0,d,F(a['head_tail']))]+[(d+x['lo'],d+x['hi'],F(x['tail_squared'])) for x in a['physical_blocks']]
        kr=json.loads(git('bdeab62ca70948e9d53e16b3cca720241fa442e6','custody/w02-int/kernel-action/1/result.json'));assert kr['status']=='PASS'
        bounds.append((487,503,F(kr['tail']['squared_upper'])))
    assert all(t>=0 for _,_,t in bounds)
    computed={}
    with tempfile.TemporaryDirectory() as temp:
        w=Path(temp);(w/'bn_energy.py').write_bytes(energy);(w/'bq_tail.py').write_bytes(source);(w/'bo_tail.py').write_bytes(headsource)
        def replay(label,raw,lo,hi,head=False):
            name=p+('_normalization.npz' if head else '_corrector.npz');(w/name).write_bytes(raw)
            aa=npz(raw);assert aa['coefficient'].shape[1]==hi-lo and rat(aa['coefficient_error'])>=0
            cmd=[sys.executable,str(w/('bo_tail.py' if head else 'bq_tail.py')),str(int(p=='odd'))]
            proc=subprocess.run(cmd,cwd=w,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            sub=out/label;sub.mkdir(exist_ok=True);(sub/'audit.log').write_text(proc.stdout)
            assert proc.returncode==0,(label,proc.returncode,proc.stdout[-1000:])
            tail=(w/(p+('_tail.npz' if head else '_U_tail.npz'))).read_bytes()
            t=npz(tail);assert int(t['order'])==(40 if head else 16)
            val=rat(t['tail'][list(map(int,t['cutoff'])).index(N)]);assert val>=0 and lo not in computed
            computed[lo]=(hi,val);(sub/'tail.npz').write_bytes(tail)
            r['records'].append({'label':label,'lo':lo,'hi':hi,'input_sha256':sha(raw),'coefficient_radius':str(rat(aa['coefficient_error'])),'tail_sha256':sha(tail),'tail_squared':str(val),'status':'PASS_REPLAY'});save()
            print('PASS',label,lo,hi,float(val),flush=True)
        # Original normalization was certified within its literal original radius in R4.39/40.
        nr=z.read(pref+p+'_normalization.npz');jr=z.read(pref+p+'_joint.npz');(w/(p+'_joint.npz')).write_bytes(jr)
        assert sha(nr)==('387c5cb78c3a0f4ed93712f937a8131bb70473ef079a86ac95b2e4d5ff016adb' if p=='even' else 'e85263de1ccc4ae6d6e3dc8cbcea03850e628c23bbc2070e412b4a7eaf8e6953')
        replay('head',nr,0,d,True)
        # Every historical enclosure is SHA-256 checked against its permanent native receipt.
        ref='da5a565b9d415c027896ee3ac1adacbe489c0d9b' if p=='even' else '508c36c59cc6155786076bc0dcb9cc383f7c688d'
        path=f'custody/w02-int/r443-initial-correctors/{p}';ir=json.loads(git(ref,path+'/result.json'));assert ir['status']=='PASS_INITIAL_CORRECTOR_REPLAY'
        for item in ir['records']:
            sub=f"{path}/{item['stage']}-{item['slot_start']}";raw=git(ref,sub+'/corrector-enclosure.npz')
            assert item['status']=='PASS' and sha(raw)==item['enclosure_sha256']
            replay(item['stage']+'-'+str(item['slot_start']),raw,d+item['slot_start'],d+item['slot_stop'])
        rr=json.loads((root/'custody/w02-int/r442-historical-reconciliation/result.json').read_text());assert rr['status']=='PASS_R442_HISTORICAL_RECEIPT_RECONCILIATION'
        for item in rr['records']:
            if item['parity']!=p:continue
            path=item['receipt_path'].rsplit('/',1)[0]+'/corrector-enclosure.npz';raw=git(item['commit'],path)
            assert sha(raw)==item['enclosure_sha256'] and blob(raw)==item['enclosure_git_blob']
            replay(item['label'],raw,d+item['start'],d+item['stop'])
        ref='c1dac4c3566bc4354d69b938572a486638ff2f9d' if p=='even' else 'c5291a798214e2f4814fca4715f7ab4932b4c6a8'
        path=f'custody/w02-int/r441-corrector-replay/{p}';fr=json.loads(git(ref,path+'/result.json'));assert fr['status']=='PASS_CORRECTOR_EXTENSION_REPLAY'
        raw=git(ref,path+'/corrector-enclosure.npz');assert sha(raw)==fr['output_sha256']
        replay('final-extension',raw,d+fr['earlier_merged_columns'],d+fr['earlier_merged_columns']+16)
        if p=='odd':
            raw=git('121e6d329e2d4ca623b57eb7cacf1fc510e7e996','custody/w02-int/kernel-pilot/odd_kernel_corrector.npz')
            assert blob(raw)=='3e57b83839176ed9b7ee3f4d313199295e202ded';k=npz(raw);assert rat(k['coefficient_error'])==F(fr['kernel']['original_radius'])
            k['coefficient_error']=np.array(fr['kernel']['replayed_radius']);buf=io.BytesIO();np.savez_compressed(buf,**k)
            replay('kernel',buf.getvalue(),487,503)
    # Concatenated operator tail squared <= sum of individual squared bounds.
    # Compare against each ORIGINAL grouped budget, not a new aggregate.
    visited=set()
    for lo,hi,original in bounds:
        j=lo;total=F(0)
        while j<hi:
            assert j in computed and j not in visited;visited.add(j)
            stop,t=computed[j];assert j<stop<=hi;total+=t;j=stop
        item={'lo':lo,'hi':hi,'replayed_squared':str(total),'original_squared':str(original),'ratio':float(total/original) if original else None,'pass':total<=original}
        r['blocks'].append(item);save()
    assert visited==set(computed) and all(x['pass'] for x in r['blocks'])
    r.update(status='PASS_ORIGINAL_STRUCTURED_TAILS',columns=bounds[-1][1],block_count=len(bounds));save();print('PASS original structured tails',p,len(bounds),flush=True)
except Exception as exc:
    import traceback
    r.update(status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
