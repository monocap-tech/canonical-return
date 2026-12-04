"""R4.0 even-sector recovery: immutable original archive inventory, no new action."""
import ast,csv,hashlib,io,json,zipfile,sys,struct
from pathlib import Path,PurePosixPath
from fractions import Fraction as F
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def header(h):
    # NPY format public versioned readers, with explicit v3 UTF-8 header.
    version=np.lib.format.read_magic(h)
    if version==(1,0):return np.lib.format.read_array_header_1_0(h)
    if version==(2,0):return np.lib.format.read_array_header_2_0(h)
    assert version==(3,0),version
    size=struct.unpack('<I',h.read(4))[0];assert size<=1000000
    raw=h.read(size);assert len(raw)==size
    a=ast.literal_eval(raw.decode('utf-8'))
    assert set(a)=={'descr','fortran_order','shape'} and isinstance(a['shape'],tuple) and isinstance(a['fortran_order'],bool)
    return a['shape'],a['fortran_order'],np.dtype(a['descr'])
def checkpoint(inventory):
    dst=out/'inventory.json'
    tmp=out/'inventory.tmp'
    tmp.write_text(json.dumps(inventory,indent=2)+'\n');tmp.replace(dst)
    r['inventory_sha256']=sha(dst.read_bytes());r['inventoried_members']=len(inventory);save()
r={'status':'INCOMPLETE','scope':'archive authentication and even input recovery; no new physical certificate','archives':{},'conditional_index':203}
save()
try:
    pin=root/'custody/ce/evidence/archive-sha256.tsv'
    assert blob(pin.read_bytes())=='27a8cc6465de311f8ae5eeb8a25e68000d77a748'
    records={x['archive']:x for x in csv.DictReader(pin.read_text().splitlines(),delimiter='\t')}
    archives={}
    for stage in ('BK','BO','BP','BU','CA'):
        name=f'CR-INT-T1D-{stage}-reproducibility.zip';rec=records[name]
        parts=sorted((root/'custody/T1D-archives/parts'/name).glob('part-*.bin'))
        assert parts and [p.name for p in parts]==[f'part-{i:04d}.bin' for i in range(len(parts))]
        raw=b''.join(p.read_bytes() for p in parts)
        assert len(raw)==int(rec['bytes']) and sha(raw)==rec['sha256']
        z=zipfile.ZipFile(io.BytesIO(raw));assert z.testzip() is None and len(set(z.namelist()))==len(z.namelist())
        assert all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in z.namelist())
        archives[stage]=z;r['archives'][stage]={'sha256':sha(raw),'bytes':len(raw),'members':len(z.namelist()),'provenance':rec['provenance']}
        save();print('archive PASS',stage,flush=True)
    # Enumerate original even payloads and relevant exact scripts without
    # guessing member locations. Read schemas, never trust numerical signs.
    inventory=[]
    for stage,z in archives.items():
        for name in z.namelist():
            p=PurePosixPath(name);base=p.name
            if not base:continue
            if any('odd' in x.lower() for x in p.parts):continue
            if not (base.endswith('.npz') or base.endswith('.py') or base.endswith('sha256.txt')):continue
            if not ('even' in name.lower() or stage=='CA' or stage=='BU' or base in ('bn_energy.py','bp_head.py','bo_tail.py','bo_normalize.py')):
                continue
            raw=z.read(name);item={'stage':stage,'member':name,'bytes':len(raw),'sha256':sha(raw)}
            if base.endswith('.npz'):
                with zipfile.ZipFile(io.BytesIO(raw)) as zz:
                    fields={}
                    # Read only NPY headers; never load huge legacy arrays.
                    for f in zz.namelist():
                        if not f.endswith('.npy'):continue
                        with zz.open(f) as h:
                            shape,fortran,dtype=header(h)
                        fields[f[:-4]]={'shape':list(shape),'dtype':str(dtype)}
                    item['fields']=fields
            inventory.append(item)
        checkpoint(inventory)
        print('schema inventory PASS',stage,len(inventory),flush=True)
    r['status']='SCHEMA_INVENTORY_PASS';save()
    # Validate the actual source identity rather than silently renaming
    # unknown historical fields. Schema inventory survives any later gate.
    def select(stage,base,even_only=False):
        hits=[a for a in inventory if a['stage']==stage and PurePosixPath(a['member']).name==base and (not even_only or '/even/' in '/'+a['member'])]
        assert len(hits)==1,(stage,base,[a['member'] for a in hits])
        a=hits[0];raw=archives[stage].read(a['member']);assert sha(raw)==a['sha256']
        with np.load(io.BytesIO(raw),allow_pickle=False) as q:return a,{k:q[k] for k in q.files}
    bk,pd=select('BK','physical_dictionary.npz',True);be,ex=select('BK','exceptional.npz',True)
    assert ex['E'].shape==(5081,121) and len(pd['indices'])==5081
    assert len(set(map(int,pd['indices'])))==5081 and sum(pd['indices']==0)==1
    assert all(int(j)%2==0 for j in pd['indices'])
    bo,normal=select('BO','even_normalization.npz')
    bj,joint=select('BO','even_joint.npz')
    bp,head=select('BP','even_head_full.npz')
    assert normal['coefficient'].shape[1]==121
    assert np.array_equal(head['indices'],np.arange(0,16385,2))
    assert head['Y'].shape==(8193,121) and int(head['scale'])==10**12
    ca,comb=select('CA','even_combined_projection.npz')
    assert comb['Y'].shape==(8193,169) and int(comb['Yscale'])==10**12
    assert np.array_equal(comb['Y'][:,:121],head['Y'])
    cu,corr=select('CA','even_merged_corrector.npz')
    assert corr['coefficient'].shape[1]==48 and len(set(map(int,corr['indices'])))==len(corr['indices'])
    ct,tail=select('CA','even_merged_tail.npz')
    assert 16384 in list(map(int,tail['cutoff']))
    selected=[bk,be,bo,bj,bp,ca,cu,ct]
    # Historical CJ four-column sign arithmetic only. Stored exact shifted
    # integer matrix (upper triangle), independent rational elimination.
    cj=root/'custody/cj/generated/cj-summary.json'
    assert blob(cj.read_bytes())=='cac85d74937bd9cd6e3c2484156f546f7a46bdf4'
    positives=[x for x in json.loads(cj.read_text()) if x['positive']]
    assert len(positives)==3 and all(x['n']==4 and F(x['lower'])>0 and 0<=F(x['qdefect'])<1 for x in positives)
    for rec in positives:
        it=iter(rec['upper_triangle']);M=[[F(0) for _ in range(4)] for _ in range(4)]
        for i in range(4):
            for j in range(i,4):M[i][j]=M[j][i]=F(next(it))
        assert next(it,None) is None
        for k in range(4):
            p=M[k][k];assert p>0
            for i in range(k+1,4):
                for j in range(k+1,4):M[i][j]-=M[i][k]*M[k][j]/p
    r.update(status='PASS_INVENTORY',selected=selected,head_rows=8193,head_columns=121,corrector_columns=48,cutoff=16384,
        scalar_fields={name:{k:str(v) for k,v in a.items() if np.ndim(v)==0} for name,a in [('head',head),('combined',comb),('corrector',corr),('tail',tail),('normalization',normal)]},
        cj_positive_records=len(positives),cj_lower=positives[0]['lower'],
        disposition='authenticated recovery and old exact sign replay only; next even parity-specific full head/mixed energy and metric proposal, retain original even four')
    save();print('PASS even archive bank 8193 x 169; CJ exact 4-column replay',flush=True)
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
