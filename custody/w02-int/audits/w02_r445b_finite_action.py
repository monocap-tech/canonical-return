"""R4.45b directed finite-action pilot on original frozen centers; no new trial selection.
One union support, common directed primitive, exact block-specific rational distances.
"""
import hashlib,io,json,sys,subprocess,tempfile,zipfile
from pathlib import Path
from fractions import Fraction as F
import numpy as np
sys.set_int_max_str_digits(0)
root=Path.cwd();out=Path(sys.argv[1]).resolve();p=sys.argv[2];part=sys.argv[3];assert p in ('even','odd');out.mkdir(parents=True,exist_ok=True)
N=16384 if p=='even' else 65536
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def git(ref,path):return subprocess.check_output(['git','show',ref+':'+path])
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as q:return {k:q[k] for k in q.files}
def rat(a):return F(str(a))
from math import isqrt,lcm
def obj(a):return np.vectorize(int,otypes=[object])(a)
def norm(a,s):
    k=sum(int(v)**2 for v in a.flat);t=isqrt(k);return F(t+(t*t<k),s)
def check(raw,h):
    assert sha(raw)==h;return raw
r={'status':'INCOMPLETE','parity':p,'cutoff':N,'promotion':'WITHHELD','records':[],'blocks':[],'scope':'directed finite action pilot under inherited signed source identities; no full action acceptance'}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
save()
try:
    bo_raw=b''.join(q.read_bytes() for q in sorted((root/'custody/T1D-archives/parts/CR-INT-T1D-BO-reproducibility.zip').glob('part-*.bin')))
    assert sha(bo_raw)=='de9ed042d12afda71513b8110d0cf10cab84451e20aa4e7546d9dde2dfb54fb4'
    z=zipfile.ZipFile(io.BytesIO(bo_raw));pref='cr_int_t1d_bo/'
    source=(root/'custody/ee/generated/sources/cr_int_t1d_bq/bq_action.py').read_bytes()
    assert blob(source)=='ad1c4d846c13e564dff37a9b492dd3fd57225ce1'
    energy=z.read(pref+'bn_energy.py');assert sha(energy)=='11f2e6aadec7f1997366b50a081bd49e80a4f368b478c41bbec740d629190efa'
    if p=='even':
        ref='3a3b96344b7f63c4996e7d31e52c193f31ee02dd';path='custody/w02-int/r421-even-energy/'
        er=json.loads(git(ref,path+'result.json'));assert er['status']=='PASS_ATTACHMENT'
        a=npz(check(git(ref,path+'expanded-action.npz'),er['action_sha256']))
        Y=a['Y'];ms=a['indices'];d=121
        assert Y.shape==(8193,249) and int(a['scale'])==10**12
        assert np.array_equal(a['blocks'],[[0,121],[121,169],[169,185],[185,201],[201,217],[217,233],[233,249]])
        bounds=[(int(lo),int(hi),rat(t)) for (lo,hi),t in zip(a['blocks'],a['finite_error'])]
        merged=npz(check(git(ref,path+'even_merged_corrector.npz'),'b0d7c5dd087297428d0c6f07cfddbc030601ce45e0e76f057a1c988429ca875b'))
    else:
        ref='07bf6e185d81561bea8502e33b3773519b3b8f0e'
        def stage(st,pin):
            path='custody/'+st+'/generated/';m=git(ref,path+'sha256.txt');assert blob(m)==pin
            h={n.removeprefix('./'):v for v,n in (l.split(maxsplit=1) for l in m.decode().splitlines())}
            return lambda n:check(git(ref,path+n),h[n])
        eg=stage('eg','06805c7f3bb20286f42ef00627937990cb9bf308')
        en=stage('en','d84732c72265bfa30f86463f8108c9e39f62880e')
        eh=json.loads(eg('extension.json'));ext=json.loads(en('extension.json'))
        assert ext['cutoff']==65536 and ext['physical_columns']==368 and ext['physical_blocks'][:-1]==eh['physical_blocks']
        ms=np.arange(1,65536,2);head=npz(eg('odd_head_full.npz'));proj=npz(en('merged/odd_combined_projection.npz'))
        assert np.array_equal(head['indices'],ms) and head['Y'].shape==(32768,119)
        assert proj['Y'].shape==(8192,487) and np.array_equal(proj['Y'][:,:119],head['Y'][:8192])
        assert int(head['scale'])==int(proj['Yscale'])==10**12
        def chunks(load,entries,pre,width):
            arr=[];ii=[]
            for c in entries:
                lo,hi=c['lo'],c['hi'];a=npz(load(f'{pre}odd_U_{lo}_{hi}.npz'));j=np.arange(lo,hi+1,2)
                assert np.array_equal(a['indices'],j) and a['Y'].shape==(len(j),width) and int(a['scale'])==10**12
                arr.append(a['Y']);ii.extend(j.tolist())
            return np.vstack(arr),np.array(ii)
        old,i=chunks(eg,eh['new_chunks'],'',352);assert np.array_equal(i,ms[8192:])
        new,i=chunks(en,ext['new_chunks'],'new/',16);assert np.array_equal(i,ms) and np.array_equal(new[:8192],proj['Y'][:,471:])
        Y=np.column_stack([head['Y'],np.vstack([proj['Y'][:,119:471],old]),new]);del old,new
        assert np.array_equal(Y[:8192],proj['Y'])
        refs={1:('bdeab62ca70948e9d53e16b3cca720241fa442e6','646bfecf2d57ec57ba4c5d8b668b0cd336ad7b59'),16385:('503de659a7c1a55d9dd988006d8b93edbca41aec','7aaec2b7480f78c838b14bf66d32b1dcbcf19227'),32769:('2fd0f354191214d9925057e6177caca4a144afa7','1d49d6bbab99eb47c02f07f14d6fcb4cb983ff16'),49153:('94fa653323a6750135217f943dbccb33a2b4c02e','d2f3bc09e8eff4ac152f5df50c65ec765e4246ab')}
        kr=[];ke=F(0)
        for lo,(commit,pin) in refs.items():
            path=f'custody/w02-int/kernel-action/{lo}/';raw=git(commit,path+'result.json');assert blob(raw)==pin
            krec=json.loads(raw);assert krec['status']=='PASS'
            k=npz(check(git(commit,path+f"odd_U_{lo}_{krec['hi']}.npz"),krec['action']['sha256']))
            assert np.array_equal(k['indices'],np.arange(lo,krec['hi']+1,2)) and int(k['scale'])==10**12 and k['Y'].shape==(8192,16)
            kr.append(k['Y']);ke+=F(krec['action']['finite_action_error'])
        Y=np.column_stack([Y,np.vstack(kr)]);d=119
        assert Y.shape==(32768,503) and sha(np.ascontiguousarray(Y,dtype='<i8').tobytes())=='1f651dc8f79bf35dff06bd201a73143ef2cf8d8712fe66de5a007adfce40ef2f'
        bounds=[(0,d,F(ext['head_error']))]+[(d+x['lo'],d+x['hi'],F(x['finite_error'])) for x in ext['physical_blocks']]+[(487,503,ke)]
        merged=npz(check(en('merged/odd_merged_corrector.npz'),'9558261d14698861a6681c8f432c717f0496de898fd312ce8020f59b466c1284'))
    assert Y.dtype==np.int64 and np.array_equal(ms,np.arange(int(p=='odd'),N+1,2))
    assert bounds[0][0]==0 and bounds[-1][1]==Y.shape[1] and all(a[1]==b[0] for a,b in zip(bounds,bounds[1:]))
    # Assemble exact same coefficient centers on the union of source labels.
    nr=z.read(pref+p+'_normalization.npz');jr=z.read(pref+p+'_joint.npz')
    assert sha(nr)==('387c5cb78c3a0f4ed93712f937a8131bb70473ef079a86ac95b2e4d5ff016adb' if p=='even' else 'e85263de1ccc4ae6d6e3dc8cbcea03850e628c23bbc2070e412b4a7eaf8e6953')
    head=npz(nr);joint=npz(jr)
    ids=np.asarray(merged['indices']);ix={int(v):i for i,v in enumerate(ids)};assert len(ix)==len(ids)
    banks=[(joint['indices'],head,0,d),(ids,merged,d,d+merged['coefficient'].shape[1])]
    if p=='odd':
        raw=git('121e6d329e2d4ca623b57eb7cacf1fc510e7e996','custody/w02-int/kernel-pilot/odd_kernel_corrector.npz')
        assert blob(raw)=='3e57b83839176ed9b7ee3f4d313199295e202ded'
        k=npz(raw);banks.append((k['indices'],k,487,503))
    scales=[int(a['coefficient_scale']) for _,a,_,_ in banks]
    assert all(v>0 for v in scales)
    CS=lcm(*scales)
    Cmat=np.zeros((len(ids),Y.shape[1]),dtype=object);ec=F(0)
    for (indices,a,lo,hi),scale in zip(banks,scales):
        rows=[ix[int(v)] for v in indices];c=obj(a['coefficient'])
        assert c.shape==(len(rows),hi-lo) and len(set(rows))==len(rows)
        Cmat[rows,lo:hi]=c*(CS//scale)
        # Exact rational identity, not rounded conversion.
        assert np.array_equal(Cmat[rows,lo:hi]*scale,c*CS)
        assert rat(a['coefficient_error'])>=0
        ec+=rat(a['coefficient_error'])
    r.update(coefficient_source_scales=list(map(str,scales)),common_coefficient_scale=str(CS),literal_scale_conversion='PASS');save()
    print('exact coefficient scale conversion PASS',p,scales,CS,flush=True)
    # Reconcile ALL source coefficient radii against the sum used above.
    tc='d18aa867cc64ca8d2b139c77470af30040cb7e8a' if p=='even' else '40fec50994b14fe8f6cade6d2eddb334de64af11'
    tr=json.loads(git(tc,f'custody/w02-int/r445-structured-tails/{p}/result.json'));assert tr['status']=='PASS_ORIGINAL_STRUCTURED_TAILS'
    assert sum((F(t['coefficient_radius']) for t in tr['records']),F(0))<=ec
    assert ec>=0
    # Pilot rows: first and last 256, with full dispatch using identical partition code.
    rows=len(ms)
    if part=='first':start,stop=0,256
    elif part=='last':start,stop=rows-256,rows
    else:
        start,stop=map(int,part.split(':'));assert 0<=start<stop<=rows
    lo,hi=int(ms[start]),int(ms[stop-1])
    r.update(status='INPUT_PASS',row_start=start,row_stop=stop,rows=stop-start,columns=Y.shape[1],support=len(ids),coefficient_error=str(ec),frozen_action_sha256=sha(np.ascontiguousarray(Y,dtype='<i8').tobytes()),source_blob=blob(source));save()
    frozen=Y[start:stop];del Y
    accum=[F(0) for _ in bounds]
    with tempfile.TemporaryDirectory() as temp:
        w=Path(temp);(w/'bn_energy.py').write_bytes(energy)
        np.savez_compressed(w/(p+'_corrector.npz'),indices=ids,coefficient=np.array(Cmat,dtype=str),coefficient_scale=str(CS),coefficient_error=str(ec))
        # Reuse archived directed primitive evaluation, but compare its
        # unrounded rational center to the literal historical action directly.
        code=source.decode()
        marker=' Y=(R@B*S+X@TB)*YS//(S*S*BS)'
        assert code.count(marker)==1
        code=code[:code.index(marker)]+''' num=R@B*S+X@TB
 den=S*S*BS
 eta=up((nR+nX*nT)*eB+(eR+eX*nT+(nX+eX)*eT+tail*len(tile)*len(rr))*(nB+eB))
 target=frozen[begin:begin+len(tile)]
 for j,(a,b,_) in enumerate(bounds):
  distance=norm(num[:,a:b]*YS-obj(target[:,a:b])*den,den*YS)
  accum[j]+=eta+distance
 print("directed tile",tile[0],tile[-1],flush=True)
'''
        import sys
        sys.path.insert(0,str(w));argv=sys.argv[:];sys.argv=['bq_action.py',str(int(p=='odd')),str(hi),str(lo)]
        try:exec(compile(code,'archived-directed-action','exec'),{'__file__':str(w/'bq_action.py'),'__name__':'__main__','frozen':frozen,'bounds':bounds,'accum':accum})
        finally:sys.argv=argv
    # Conservative sum of per-tile Frobenius bounds; allocate each original
    # global budget proportionally to covered rows (exact rational).
    for (a,b,original),v in zip(bounds,accum):
        allowance=original*F(stop-start,rows)
        r['blocks'].append({'lo':a,'hi':b,'directed_error':str(v),'allocated_original_error':str(allowance),'ratio':float(v/allowance),'pass':v<=allowance})
    save();assert all(t['pass'] for t in r['blocks'])
    r.update(status='PASS_FINITE_ACTION_SHARD',full_rows=rows,block_count=len(bounds));save()
    print('PASS directed finite action shard',p,start,stop,flush=True)
except Exception as exc:
    import traceback
    r.update(status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
