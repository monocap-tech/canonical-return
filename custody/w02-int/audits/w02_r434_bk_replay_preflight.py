"""R4.34: independent frozen BK coordinate/Gram checks and replay dependency census.
Do not confuse archive availability or stored error bounds with original enclosure regeneration.
"""
import hashlib,io,json,sys,zipfile,tempfile
from pathlib import Path
from fractions import Fraction as F
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p,h,git=False):
    b=p.read_bytes();assert (blob(b) if git else sha(b))==h,p;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def ceil(q):return -((-q.numerator)//q.denominator)
def bareiss(A):
    B=A.astype(object).tolist();prev=1
    for k in range(len(B)):
        pivot=int(B[k][k])
        if pivot<=0:return False,k
        for i in range(k+1,len(B)):
            for j in range(i,len(B)):
                num=int(B[i][j])*pivot-int(B[i][k])*int(B[k][j])
                v,rem=divmod(num,prev);assert rem==0
                B[i][j]=B[j][i]=v
        prev=pivot
    return True,len(B)
r={'status':'INCOMPLETE','scope':'frozen BK rank, deficit census, archived Gram center sign and BI/BJ/BK replay dependency readiness; not original large comparator regeneration','standing_conditional_index':203,'candidate_conditional_index':202,'promotion':'WITHHELD'}
save()
try:
    p=json.loads(read(root/'custody/w02-int/r433-surplus-attachment/result.json','96baa41e54a80dd8da0cae4a1437246a61daec6f',True));assert p['status']=='PASS_SURPLUS_ATTACHMENT'
    arcroot=root/'custody/T1D-archives/parts'
    pins={'AQ':'c9fe0317fe09bb25b92736310772e9026a6a492f','AW':'e07096f41308fedfae6d9fc5f485e48d59c66065','BJ':'1bf491bfaa07c6cc6d13174361b192f85cb130bd','BI':'607c09bcf342690c305ebb2e5902d167d380e403','AZ':'b2e78fb91c7b165cc5ea2ff5620e8aebfec4637d','BD':'9338ddf46e24310e257190b6ea0ffa09fe9c8805','BA':'82b22301416f6c99c6682a1b8f5cb3d6ff7ab3bd','BG':'964b052b07cbd9afdf6eda74f523058d42350516','BH':'f3d412ca22e99ad495979f9b51c0818385c141ec'}
    arcs={};tmp=tempfile.TemporaryDirectory()
    for st,pin in pins.items():
        parts=sorted((arcroot/f'CR-INT-T1D-{st}-reproducibility.zip').glob('part-*.bin'))
        assert len(parts)==1,st
        raw=read(parts[0],pin,True);arcs[st]=zipfile.ZipFile(io.BytesIO(raw))
    raw=b''.join(p.read_bytes() for p in sorted((arcroot/'CR-INT-T1D-BK-reproducibility.zip').glob('part-*.bin')))
    assert sha(raw)=='805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac';arcs['BK']=zipfile.ZipFile(io.BytesIO(raw))
    for name,size,digest in [('even',111791850,'649b2ff7d909fa85bb3319489a25d236fb9285fb9c08f42e0f8240ff0e0291e9'),('odd',115503553,'184ea2bf757fd6f85958ac5e8df296c207cf73115e65bb91d6de9686852a8d7c')]:
        parts=sorted((arcroot/f'CR-INT-T1D-BI-{name}-projected-checkpoint.zip').glob('part-*.bin'))
        dest=Path(tmp.name)/(name+'.zip')
        with dest.open('wb') as f:
            for x in parts:f.write(x.read_bytes())
        with dest.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==digest
        assert dest.stat().st_size==size;arcs['BI-'+name]=zipfile.ZipFile(dest)
    inventory={st:[{'member':x.filename,'bytes':x.file_size} for x in z.infolist() if not x.is_dir()] for st,z in arcs.items()}
    (out/'archive-inventory.json').write_text(json.dumps(inventory,indent=2)+'\n')
    r.update(status='ARCHIVE_INVENTORY_PASS',archives=len(arcs),inventory_sha256=sha((out/'archive-inventory.json').read_bytes()))
    save()
    bk=arcs['BK'];bj=arcs['BJ'];bi=arcs['BI'];aq=npz(arcs['AQ'].read('aq_deficits.npz'));low=npz(arcs['AW'].read('aw_low_bounds.npz'))['d'];W=10**8
    assert arcs['AQ'].read('aq_deficits.npz')==arcs['AW'].read('aq_deficits.npz')
    results={}
    for name,par,d,m,k,mu,gl,ridge in [('even',0,121,5081,4960,F(17,10000),F(177,100),1024),('odd',1,119,5143,5024,F(53,10000),F(187,100),512)]:
        ex=npz(bk.read(name+'/exceptional.npz'));dic=npz(bk.read(name+'/physical_dictionary.npz'));gram=npz(bk.read(name+'/physical_gram.npz'))
        N=ex['E'].astype(np.int64);S=int(ex['scale']);assert N.shape==(m,d) and S==2**23 and int(ex['k'])==k
        assert m*int(np.max(np.abs(N)))**2+S*S<2**63
        G=N.T@N-S*S*np.eye(d,dtype=np.int64)
        defect=F(max(sum(abs(int(v)) for v in row) for row in G),S*S)
        assert defect<1 and defect<=F(str(ex['dE']))
        pl=np.arange(1 if par else 2,1024,2,dtype=np.int64);lj=pl[2*low[pl]<W]
        j=np.r_[lj,aq[f'j{par}']];w=np.r_[W-2*low[lj],aq[f'b{par}']]
        if not par:
            f=npz(bk.read(name+'/pole.npz'));b0=F(str(f['b0']));assert b0*W==int(b0*W)
            assert b0==F(W-2*int(low[0]),W)
            j=np.r_[j,0];w=np.r_[w,int(b0*W)]
        assert np.array_equal(j,dic['indices']) and np.array_equal(w,dic['weights'])
        K=gram['K'];scale=int(gram['scale']);err=F(str(gram['error']))
        assert K.shape==(d,d) and np.array_equal(K,K.T) and err>=0
        # Independently test the actual archived Gram center plus its recorded norm radius.
        # The radius itself is inherited, not re-derived here.
        A=K.astype(object)-ceil((gl+err)*scale)*np.eye(d,dtype=object)
        B=ceil((F(12)-err)*scale-1)*np.eye(d,dtype=object)-K.astype(object)
        a,pa=bareiss(A);b,pb=bareiss(B);assert a and b
        # Historical manifest pins, locate exact bytes across available archives.
        wanted={}
        for data in (bj.read(name+'/bj_input_sha256.txt'),bi.read(name+'/bi_projected_sha256.txt')):
            for ln in data.decode().splitlines():
                if not ln.strip():continue
                h,n=ln.split(maxsplit=1);n=n.removeprefix('./');assert n not in wanted or wanted[n]==h;wanted[n]=h
        required={}
        for n,h in wanted.items():
            matches=[];candidates=[]
            order=['BI-'+name,'BK','BJ','BI','AZ','BD','BA','BG','BH','AQ','AW']
            for st in order:
                z=arcs[st]
                for x in z.infolist():
                    if x.is_dir() or Path(x.filename).name!=Path(n).name:continue
                    candidates.append(st+':'+x.filename)
                    with z.open(x) as f:actual=hashlib.file_digest(f,'sha256').hexdigest()
                    if actual==h:matches.append(st+':'+x.filename)
            required[n]={'sha256':h,'matches':matches,'candidate_locations':candidates}
        missing=[n for n,x in required.items() if not x['matches']]
        results[name]={'frozen_rank':d,'actual_N_gram_defect':str(defect),'archived_N_gram_defect':str(ex['dE']),'original_deficit_dictionary':'PASS','archived_physical_Gram_center_with_recorded_radius':'PASS','Gram_lower_pivots':pa,'Gram_upper_pivots':pb,'historical_manifest_entries':len(wanted),'matched_entries':len(wanted)-len(missing),'missing_entries':missing,'manifest':required,'pole_update_requires_exact_original_Z_or_recomputed_V_Y_action':'OPEN'}
        r['parities']=results;save()
    r.update(status='PASS_BK_FROZEN_PREFLIGHT',replay_readiness='BLOCKED' if any(x['missing_entries'] for x in results.values()) else 'MANIFEST_MATCHES_READY_FOR_RECONSTRUCTION',remaining=['rebuild actual BI/BJ comparator with original V/Y and recomputed pole correction for actual trial Z','test spectral complement against frozen N, not a replacement eigenspace','verify physical Gram radius source and original lift/action chain','review original source/form-domain proof'])
    save();print(json.dumps(r,indent=2),flush=True)
except Exception as exc:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
