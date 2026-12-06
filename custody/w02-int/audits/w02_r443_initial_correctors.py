"""Authenticate initial BQ/BU/BY/BZ/CA archives and replay seven literal batches.
No numerical proposals are generated. Original receiver radii are a later gate.
"""
import csv,hashlib,io,json,subprocess,sys,zipfile
from pathlib import Path,PurePosixPath
import numpy as np
sys.set_int_max_str_digits(0)
root=Path.cwd(); out=Path(sys.argv[1]).resolve(); p=sys.argv[2]
assert p in ('even','odd')
out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def load(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as q:return {k:q[k] for k in q.files}
def obj(a):return np.vectorize(int,otypes=[object])(a)
pin=(root/'custody/ce/evidence/archive-sha256.tsv').read_bytes()
assert blob(pin)=='27a8cc6465de311f8ae5eeb8a25e68000d77a748'
records={x['archive']:x for x in csv.DictReader(pin.decode().splitlines(),delimiter='\t')}
plans={'even':{'BU':[0],'BZ':[16],'CA':[32]},'odd':{'BQ':[0],'BY':[16,32],'CA':[48]}}[p]
merged_path={'even':'custody/w02-int/r421-even-energy/even_merged_corrector.npz','odd':'custody/en/generated/merged/odd_merged_corrector.npz'}[p]
merged_sha={'even':'b0d7c5dd087297428d0c6f07cfddbc030601ce45e0e76f057a1c988429ca875b','odd':'9558261d14698861a6681c8f432c717f0496de898fd312ce8020f59b466c1284'}[p]
mb=(root/'merged-evidence'/merged_path).read_bytes();assert sha(mb)==merged_sha
m=load(mb);M=obj(m['coefficient']);ix={int(k):i for i,k in enumerate(m['indices'])}
assert len(ix)==len(m['indices']) and M.shape[1]==(128 if p=='even' else 368)
r={'status':'INCOMPLETE','parity':p,'promotion':'WITHHELD','standing_conditional_index':203,'candidate_conditional_index':202,'archives':{},'records':[]}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
save()
try:
    for stage,slots in plans.items():
        name=f'CR-INT-T1D-{stage}-reproducibility.zip';rec=records[name]
        parts=sorted((root/'custody/T1D-archives/parts'/name).glob('part-*.bin'))
        assert parts and [x.name for x in parts]==[f'part-{i:04d}.bin' for i in range(len(parts))]
        raw=b''.join(x.read_bytes() for x in parts);assert len(raw)==int(rec['bytes']) and sha(raw)==rec['sha256']
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            assert len(z.namelist())==len(set(z.namelist()))
            candidates={k:{} for k in slots}
            members=[]
            for member in z.namelist():
                if PurePosixPath(member).name!=p+'_corrector.npz':continue
                data=z.read(member);a=load(data)
                required={'indices','new','coefficient','coefficient_scale','coefficient_error','P','Pn','Z','Zscale','C'}
                assert required<=set(a), (stage,member,sorted(a))
                U=obj(a['coefficient']);S=int(a['coefficient_scale'])
                assert U.shape[1]==16 and len(a['new'])==16 and S==int(m['coefficient_scale'])
                assert len(set(map(int,a['indices'])))==len(a['indices'])
                emb=np.zeros((len(ix),16),dtype=object)
                if not all(int(k) in ix for k in a['indices']):continue
                emb[[ix[int(k)] for k in a['indices']]]=U
                matches=[k for k in slots if np.array_equal(emb,M[:,k:k+16])]
                members.append({'member':member,'sha256':sha(data),'matches':matches})
                assert len(matches)<=1
                if matches:
                    candidates[matches[0]].setdefault(sha(data),(data,[]))[1].append(member)
            r['archives'][stage]={'sha256':sha(raw),'bytes':len(raw),'provenance':rec['provenance'],'members':members};save()
            for k in slots:
                assert len(candidates[k])==1, (stage,k,'missing or nonidentical historical payloads',list(candidates[k]))
                digest,(data,names)=next(iter(candidates[k].items()))
                path=f'archive-input/{p}/{stage}-{k}/{p}_corrector.npz';dest=root/'extension-evidence'/path
                dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
                sub=out/f'{stage}-{k}';sub.mkdir(exist_ok=True)
                item={'stage':stage,'slot_start':k,'slot_stop':k+16,'members':names,'archive_member_sha256':digest,'archive_member_git_blob':blob(data),'status':'DISPATCHED'}
                r['records'].append(item);save()
                proc=subprocess.run([sys.executable,'custody/w02-int/audits/w02_r442_historical_correctors.py',str(sub),p,path,blob(data)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
                (sub/'audit.log').write_text(proc.stdout);print(proc.stdout,flush=True)
                assert proc.returncode==0,(stage,k,proc.returncode)
                receipt=json.loads((sub/'result.json').read_text());e=receipt['extension']
                assert receipt['status']=='PASS_HISTORICAL_CORRECTOR_REPLAY' and e['merged_column_start_zero_based']==k and e['merged_column_stop_exclusive']==k+16
                assert sha((sub/'corrector-enclosure.npz').read_bytes())==receipt['output_sha256']
                item.update(status='PASS',radius_ratio=e['radius_ratio_diagnostic'],receipt_sha256=sha((sub/'result.json').read_bytes()),enclosure_sha256=receipt['output_sha256']);save()
    expected=list(range(0,48 if p=='even' else 64,16))
    assert sorted(x['slot_start'] for x in r['records'])==expected and all(x['status']=='PASS' for x in r['records'])
    r.update(status='PASS_INITIAL_CORRECTOR_REPLAY',columns=len(expected)*16,remaining=['original receiver radii','directed action and structured tail acceptance','signed source identity and form-domain review']);save()
    print('PASS initial',p,r['columns'],flush=True)
except Exception as exc:
    import traceback
    r.update(status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
