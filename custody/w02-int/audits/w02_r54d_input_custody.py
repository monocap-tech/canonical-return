"""Recover original residual input producers, without rerunning numerics."""
import hashlib,zipfile,io,json,sys,ast
from pathlib import Path
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','archives':{},'standing_conditional_index':202,'scope':'source extraction only; no mathematical acceptance'}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
save()
try:
 for tag,pin in [('AS','a0bd62b4e484cf43fe78afdfc2cc7ef88a067b37'),('BB','22ec122809b530ba69b8a5f5b13270e049899193'),('BJ','1bf491bfaa07c6cc6d13174361b192f85cb130bd'),('BO','2f6a3efdc0efa82a81a7e7939ac9f7ebdf408a22')]:
    parts=sorted(Path(f'custody/T1D-archives/parts/CR-INT-T1D-{tag}-reproducibility.zip').glob('part-*.bin'))
    assert parts and blob(parts[0].read_bytes())==pin
    raw=b''.join(p.read_bytes() for p in parts);digest=hashlib.sha256(raw).hexdigest()
    if tag=='BO':assert digest=='de9ed042d12afda71513b8110d0cf10cab84451e20aa4e7546d9dde2dfb54fb4'
    else:assert len(parts)==1
    a={'sha256':digest,'members':[]};r['archives'][tag]=a
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
      assert len(z.namelist())==len(set(z.namelist()))
      for name in z.namelist():
        p=Path(name);assert not p.is_absolute() and '..' not in p.parts
        if p.suffix not in ('.py','.txt','.log','.md','.json'):continue
        b=z.read(name);d=out/'sources'/tag/p;d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(b)
        a['members'].append({'member':name,'blob':blob(b),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)})
    save()
 assert any(x['member'].endswith('pole_vectors.py') for x in r['archives']['BJ']['members'])
 r['status']='PASS_SOURCE_RECOVERY';save()
except Exception as e:
 r.update(status='FAILED',error=repr(e));save();raise
