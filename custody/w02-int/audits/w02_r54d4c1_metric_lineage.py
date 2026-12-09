"""Recover historical metric assembly sources; do not assume interval overlap is containment."""
import hashlib,zipfile,json,sys,subprocess
from pathlib import Path
root=Path('custody/T1D-archives/parts');out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
pins={'BC':'a7c8b8583ec63e25b10e0b5dcee6f76878edbfb0','BD':'c7115ff317494ebe85667820ba256f940c3ea29f','BE':'889c640d87277715b2da0d7a6d5c15ea3bb50f6f','BF':'b7933231c8b6ce5a708f13a93a98070038f4f3e0','BG':'8dd6aacd515dd44bc02aa3c173bde61c0148b3b6','BH':'8297ed58efd435a83240dbc4253fdc1000ee98c0','BI':'2608eedd924911134251b0dbf1d806aaa1473dda'}
r={'status':'INCOMPLETE','scope':'historical source lineage only','archives':{},'standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
save()
try:
 for tag,pin in pins.items():
    folder=root/f'CR-INT-T1D-{tag}-reproducibility.zip'
    assert subprocess.check_output(['git','rev-parse','HEAD:'+str(folder)],text=True).strip()==pin
    parts=sorted(folder.glob('part-*.bin'));assert parts
    import io
    raw=b''.join(p.read_bytes() for p in parts)
    a={'sha256':hashlib.sha256(raw).hexdigest(),'selected':[]};r['archives'][tag]=a
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        for n in z.namelist():
            p=Path(n)
            if p.suffix not in ('.py','.md','.log','.txt'):continue
            b=z.read(n)
            if p.suffix=='.py' and not any(x in b for x in (b'bb_metric',b'Dlo',b'Qlo',b'Klo',b'bi_metric')):continue
            if p.suffix in ('.log','.txt') and not any(x in p.name.lower() for x in ('metric','sha256')):continue
            assert not p.is_absolute() and '..' not in p.parts
            dst=out/'sources'/tag/p;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(b)
            a['selected'].append({'name':n,'sha256':hashlib.sha256(b).hexdigest()})
    save()
 r['status']='PASS_METRIC_SOURCE_LINEAGE_RECOVERY';save()
except Exception as e:r.update(status='FAILED',error=repr(e));save();raise
