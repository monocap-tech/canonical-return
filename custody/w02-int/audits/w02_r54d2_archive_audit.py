"""R5.4d.2: authenticate archived bytes; no numerical replay or acceptance."""
import hashlib, io, json, sys, zipfile
from pathlib import Path
from collections import defaultdict
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
base=Path('custody/w02-int/r54d-input-custody')
receipt=json.loads((base/'result.json').read_text())
root=Path('custody/T1D-archives/parts')
tags=('AS','BB','BJ','BO','BC','BD','BI','BK','BL','BM','BN')
manifest={'AS':'array_sha256.txt','BB':'bb_sha256.txt','BJ':'bj_archive_sha256.txt','BO':'cr_int_t1d_bo/bo_sha256.txt'}
r={'status':'INCOMPLETE','scope':'byte identity only; no numerical replay, analytic or Lean acceptance','archives':{},'primary_manifests':{},'upstream_manifests':{},'standing_conditional_index':202}
def save(): (out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def digest(f):
    h=hashlib.sha256()
    for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()
def lines(b):
    return [tuple(l.split(maxsplit=1)) for l in b.decode().splitlines() if l.strip()]
save()
try:
    all_members=defaultdict(list); manifests={}; bytag={}
    for tag in tags:
        parts=sorted((root/f'CR-INT-T1D-{tag}-reproducibility.zip').glob('part-*.bin'))
        assert parts,tag
        raw=b''.join(p.read_bytes() for p in parts); ah=sha(raw)
        if tag in receipt['archives']:assert ah==receipt['archives'][tag]['sha256'],tag
        z=zipfile.ZipFile(io.BytesIO(raw))
        names=[n for n in z.namelist() if not n.endswith('/')]
        assert len(names)==len(set(names))
        hashes={}
        for n in names:
            with z.open(n) as f: h=digest(f)
            hashes[n]=h;all_members[h].append([tag,n])
            if n.endswith('_sha256.txt') or n.endswith('array_sha256.txt'):
                manifests[(tag,n)]=z.read(n)
        if tag in manifest:
            manifests[(tag,manifest[tag])]=z.read(manifest[tag])
            for m in receipt['archives'][tag]['members']:
                assert hashes[m['member']]==m['sha256'],(tag,m['member'])
                assert sha((base/'sources'/tag/m['member']).read_bytes())==m['sha256'],(tag,m['member'],'extracted')
        bytag[tag]=hashes
        r['archives'][tag]={'sha256':ah,'members':len(names),'recovered_members_verified':len(receipt['archives'].get(tag,{}).get('members',[]))}
        save()
    def check(tag,path):
        result={'same_archive':[],'same_archive_mismatch':[],'other_archive_digest_match':[],'unlocated':[]}
        parent=Path(path).parent
        for h,n in lines(manifests[tag,path]):
            assert len(h)==64 and all(c in '0123456789abcdef' for c in h)
            target=str(parent/n)
            row={'name':n,'sha256':h}
            actual=bytag[tag].get(target)
            if actual==h:result['same_archive'].append(row)
            elif actual is not None:result['same_archive_mismatch'].append(dict(row,actual=actual))
            elif h in all_members:result['other_archive_digest_match'].append(dict(row,locations=all_members[h]))
            else:result['unlocated'].append(row)
        return result
    for tag,path in manifest.items():r['primary_manifests'][tag]=check(tag,path)
    for tag,path in sorted(manifests):
        if (tag=='BJ' and path.endswith('bj_input_sha256.txt')) or (tag in ('BK','BL','BM','BN') and Path(path).name==tag.lower()+'_sha256.txt'):
            r['upstream_manifests'][tag+'/'+path]=check(tag,path)
    assert not any(x['same_archive_mismatch'] for x in r['primary_manifests'].values())
    r['status']='PASS_ARCHIVE_BYTE_AUDIT_WITH_OPEN_DEPENDENCIES' if any(x['unlocated'] or x['same_archive_mismatch'] for x in [*r['primary_manifests'].values(),*r['upstream_manifests'].values()]) else 'PASS_ARCHIVE_BYTE_AUDIT'
    save()
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
