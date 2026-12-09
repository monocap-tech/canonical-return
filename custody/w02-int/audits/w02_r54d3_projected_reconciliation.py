"""R5.4d.3: reconcile original projected checkpoint member identities; no dense replay."""
import hashlib,json,sys,zipfile,tempfile,shutil,subprocess,ast,struct
from pathlib import Path
from collections import defaultdict
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
prev=json.loads(Path('custody/w02-int/r54d2-archive-audit/result.json').read_text())
root=Path('custody/T1D-archives/parts')
archives={'BC-projected-checkpoint':'2086947019219f4b476aa8eb86a17102b25b618e','BD-projected-checkpoint':'258e6bbbc56d8f08dc1e88efd7a32f22dbb3beda','BI-even-projected-checkpoint':'dc57b6ab255507c26bb7d9449835e6281d6bcaf7','BI-odd-projected-checkpoint':'7571291fa64d521ab6f6b2a793457cc6d1fc45ad'}
targets={k.split('/')[1]:v['unlocated'] for k,v in prev['upstream_manifests'].items() if k.startswith('BJ/')}
assert set(targets)=={'even','odd'} and all(len(v)==5 for v in targets.values())
r={'status':'INCOMPLETE','scope':'archive identity and literal carrier coordinates only; no analytic or spectral acceptance','archives':{},'targets':{},'carrier_coordinates':{},'standing_conditional_index':202}
def save(): (out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def digest(f):
    h=hashlib.sha256()
    for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()
def npy(f):
    assert f.read(6)==b'\x93NUMPY'
    v=f.read(2); assert v in (b'\x01\x00',b'\x02\x00',b'\x03\x00')
    n=struct.unpack('<H' if v[0]==1 else '<I',f.read(2 if v[0]==1 else 4))[0]
    header=ast.literal_eval(f.read(n).decode('utf8' if v[0]==3 else 'latin1').strip())
    return {'shape':list(header['shape']),'descr':header['descr'],'fortran_order':header['fortran_order'],'payload_sha256':digest(f)}
save()
try:
    wanted={x['sha256'] for v in targets.values() for x in v}
    basenames={x['name'] for v in targets.values() for x in v}
    hits=defaultdict(list); candidates=defaultdict(list); coords={}
    for tag,tree in archives.items():
        folder=root/f'CR-INT-T1D-{tag}.zip'
        assert subprocess.check_output(['git','rev-parse','HEAD:'+str(folder)],text=True).strip()==tree,(tag,'tree')
        parts=sorted(folder.glob('part-*.bin'));assert parts
        assert [p.name for p in parts]==[f'part-{i:04d}.bin' for i in range(len(parts))],tag
        h=hashlib.sha256()
        with tempfile.TemporaryFile() as raw:
            for p in parts:
                with p.open('rb') as f:
                    for b in iter(lambda:f.read(1<<20),b''):h.update(b);raw.write(b)
            raw.seek(0)
            with zipfile.ZipFile(raw) as z:
                names=[x for x in z.namelist() if not x.endswith('/')]
                assert len(names)==len(set(names))
                entries=[]
                for name in names:
                    with z.open(name) as f: d=digest(f)
                    item={'archive':tag,'member':name,'sha256':d,'bytes':z.getinfo(name).file_size}
                    entries.append(item)
                    if Path(name).name in basenames:candidates[Path(name).name].append(item)
                    if d in wanted:
                        hits[d].append(item)
                        if Path(name).name=='az_carr.npy':
                            with z.open(name) as f: coords[d]=npy(f)
                        elif Path(name).name=='bb_metric_input.npz':
                            with tempfile.TemporaryFile() as nf:
                                with z.open(name) as f:shutil.copyfileobj(f,nf)
                                nf.seek(0)
                                with zipfile.ZipFile(nf) as nz:
                                    if 'carr.npy' in nz.namelist():
                                        with nz.open('carr.npy') as f:coords[d]=npy(f)
                r['archives'][tag]={'tree':tree,'parts':len(parts),'sha256':h.hexdigest(),'members':entries}
        save()
    for par,items in targets.items():
        r['targets'][par]=[dict(x,matches=hits[x['sha256']],same_name_candidates=candidates[x['name']]) for x in items]
        m={x['name']:x['sha256'] for x in items}
        a=coords.get(m['az_carr.npy']);b=coords.get(m['bb_metric_input.npz'])
        r['carrier_coordinates'][par]={'standalone':a,'metric_embedded':b,'literal_payload_match':a==b if a is not None and b is not None else None}
    r['matched']=sum(bool(x['matches']) for items in r['targets'].values() for x in items)
    r['status']='PASS_PROJECTED_INPUT_IDENTITY' if r['matched']==10 else 'PARTIAL_PROJECTED_INPUT_IDENTITY'
    save()
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
