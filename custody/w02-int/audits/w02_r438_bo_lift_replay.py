"""R4.38 replay the original BO constrained lift on literal historical inputs.
Recompute physical overlap and KKT inverse residuals; compare reconstructed
coefficient enclosure against the original one. The BN signed energy input
and special-function enclosure model remain inherited.
"""
import hashlib,io,json,os,subprocess,sys,tempfile,zipfile,shutil
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]).resolve();name=sys.argv[2];p=int(name=='odd')
assert name in ('even','odd');out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','parity':name,'scope':'BO physical overlap and constrained KKT coefficient replay on inherited BN energy','promotion':'WITHHELD','standing_conditional_index':203,'candidate_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def obj(a):return np.vectorize(int,otypes=[object])(a)
def norm(A,s):
    q=sum(int(x)**2 for x in A.flat);v=isqrt(q);return F(v+(v*v<q),s)
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
save()
try:
    q=(root/'custody/w02-int/r437a-quotient-rank-repair/result.json').read_bytes()
    assert blob(q)=='46e666cc0e652a1cdeed4cb23c020c3f7b74bf84'
    assert json.loads(q)['status']=='PASS_BILATERAL_TRIAL_QUOTIENT_RANK'
    pins={'BL':'3aef5d37ef9bbf4eee9243c48d5d015a9d23a91f','BM':'1b1e6024b47eda65d485bed16a1f39bea36f6b84','BN':'21e3c1e802d4085d44cd684e63e49facc55a9b7e','BO':'2f6a3efdc0efa82a81a7e7939ac9f7ebdf408a22','BK':'55f2ec2142715ad65731694991017ece0565a06f'}
    archives={}
    for st,pin in pins.items():
        parts=sorted((root/'custody/T1D-archives/parts'/f'CR-INT-T1D-{st}-reproducibility.zip').glob('part-*.bin'))
        assert parts and blob(parts[0].read_bytes())==pin
        raw=b''.join(x.read_bytes() for x in parts)
        digests={'BL':'8270a06341eff213ee253173e775d63447abeaf22267f53d6e10f80c2601542e','BM':'552709f462899d70dc517e332d35ffb6980d89bd9791c51ef6a81ab5ab67bfe0','BN':'bbacffd4300d895415b7506d69bd51cbc8437e6017b2851e2f62879ee35b3d5a','BO':'de9ed042d12afda71513b8110d0cf10cab84451e20aa4e7546d9dde2dfb54fb4','BK':'805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac'}
        assert sha(raw)==digests[st],st
        z=zipfile.ZipFile(io.BytesIO(raw));assert z.testzip() is None;archives[st]=z
        r.setdefault('archives',{})[st]={'sha256':sha(raw),'parts':len(parts),'bytes':len(raw)}
    import posixpath
    def get(st,n):
        z=archives[st];prefix='cr_int_t1d_'+st.lower()
        candidates=[x for x in z.namelist() if x.endswith('/'+n) or x==n]
        exact=[x for x in candidates if x in (prefix+'/'+n,n) or x.endswith('/'+prefix+'/'+n)]
        assert len(exact)==1,(st,n,exact,candidates)
        x=exact[0];b=z.read(x)
        r.setdefault('member_selection',{})[st+'/'+n]={'selected':x,'sha256':sha(b),'other_versions':[{'member':k,'sha256':sha(z.read(k))} for k in candidates if k!=x]}
        return b,x
    with tempfile.TemporaryDirectory() as t:
        parent=Path(t)
        dirs={st:parent/('cr_int_t1d_'+st.lower()) for st in pins}
        for d in dirs.values():d.mkdir()
        wanted={'BL':[name+'_lift.npz'],'BM':[name+'_moments.npz'],'BN':[name+'_indices.npy',name+'_extension_lift.npz',name+'_extension_energy.npz',name+'_extension_precondition.npz'],'BO':['bn_energy.py','bo_lifts.py','bo_joint.py','bo_normalize.py',name+'_overlap.npz',name+'_joint.npz',name+'_normalization.npz'],'BK':[name+'/physical_dictionary.npz',name+'/exceptional.npz']}
        for st,ns in wanted.items():
            z=archives[st];manifests=[x for x in z.namelist() if x.endswith('sha256.txt')]
            manifest_lines=[]
            for x in manifests:
                try:
                    for line in z.read(x).decode().splitlines():
                        a=line.split(maxsplit=1)
                        if len(a)==2 and len(a[0])==64:manifest_lines.append((a[0],a[1].lstrip('*'),x))
                except UnicodeDecodeError:continue
            for n in ns:
                b,member=get(st,n);dest=dirs[st]/n;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
                # Match full member identity, not the leaf filename. Some
                # historical manifests are relative to the stage directory,
                # others to its parent. A bare filename is admissible only
                # for a manifest in the selected member's own directory.
                claims=[]
                for h,k,manifest in manifest_lines:
                    k=k.removeprefix('./')
                    options={posixpath.normpath(posixpath.join(posixpath.dirname(manifest),k))}
                    if '/' in k:options.add(posixpath.normpath(k))
                    if member in options:claims.append(h)
                match=sha(b) in claims
                if claims:assert match,(st,n,member,claims)
                r.setdefault('inputs',{})[st+'/'+n]={'member':member,'sha256':sha(b),'archived_manifest_match':match,'immutable_archive':True}
        r['status']='EXACT_STAGE_MEMBERS_AUTHENTICATED';save()
        bo=dirs['BO'];old=npz((bo/(name+'_joint.npz')).read_bytes());oldnorm=npz((bo/(name+'_normalization.npz')).read_bytes());oldov=npz((bo/(name+'_overlap.npz')).read_bytes())
        assert sha((bo/'bn_energy.py').read_bytes())=='11f2e6aadec7f1997366b50a081bd49e80a4f368b478c41bbec740d629190efa'
        assert sha((bo/(name+'_joint.npz')).read_bytes())==('385a26a58a05ab1abd0d6556546ee0a30e0d4e0ff9fceb18660a6bc34d546b98' if p else '4897f63d421b3b13ca86bfdd2400ab8c0cb03c8024da24c3f8b821e0af2fde98')
        assert sha((bo/(name+'_normalization.npz')).read_bytes())==('e85263de1ccc4ae6d6e3dc8cbcea03850e628c23bbc2070e412b4a7eaf8e6953' if p else '387c5cb78c3a0f4ed93712f937a8131bb70473ef079a86ac95b2e4d5ff016adb')
        r['normalization_fields']={k:{'shape':list(v.shape),'dtype':str(v.dtype)} for k,v in oldnorm.items()}
        shutil.copyfile(bo/'bo_normalize.py',out/'bo_normalize.py')
        save()
        env=os.environ.copy();env.update(OPENBLAS_NUM_THREADS='2',PYTHONUNBUFFERED='1')
        def run(n):
            r['status']='RUNNING_'+n;save()
            with (out/(n+'.log')).open('w') as f:
                proc=subprocess.Popen([sys.executable,n,str(p)],cwd=bo,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1)
                for line in proc.stdout:print(line,end='',flush=True);f.write(line);f.flush()
                assert proc.wait()==0,n
        run('bo_lifts.py')
        newov=npz((bo/(name+'_overlap.npz')).read_bytes())
        assert np.array_equal(newov['indices'],oldov['indices'])
        assert int(newov['scale'])==int(oldov['scale'])
        diff=norm(obj(newov['H'])-obj(oldov['H']),int(newov['scale']))
        r['overlap']={'center_difference':str(diff),'new_radius':str(newov['error']),'old_radius':str(oldov['error']),'literal_center':diff==0}
        assert diff<=F(str(newov['error']))+F(str(oldov['error']))
        save();run('bo_joint.py')
        new=npz((bo/(name+'_joint.npz')).read_bytes());assert np.array_equal(new['indices'],old['indices'])
        assert int(new['scale'])==int(old['scale'])
        S=int(old['scale']);assert F(str(new['rho']))<F(1,2)
        # Both exact coefficients are defined by the same physical overlap,
        # signed-energy matrix, and four moment rows, independently of proposals.
        diff=norm(obj(new['coefficient'])-obj(old['coefficient']),S*S)
        newerr=F(str(new['coefficient_error']));olderr=F(str(old['coefficient_error']))
        transfer=diff+newerr
        r['joint']={'coefficient_center_difference':str(diff),'reconstructed_radius':str(newerr),'original_radius':str(olderr),'transferred_radius':str(transfer),'original_radius_sufficient':transfer<=olderr,'literal_center':diff==0,'KKT_residual':str(new['rho']),'moment_rows':4,'dimension':new['coefficient'].shape[1]}
        for n in (name+'_overlap.npz',name+'_joint.npz'):
            shutil.copyfile(bo/n,out/n)
        r['output_sha256']={n:sha((out/n).read_bytes()) for n in (name+'_overlap.npz',name+'_joint.npz','bo_normalize.py')}
        r.update(status='PASS_BO_JOINT_REPLAY' if transfer<=olderr else 'PASS_BO_JOINT_REPLAY_NEW_RADIUS',remaining=['attach reconstructed joint radius to literal archived normalization map','independent BN signed-energy enclosure acceptance','corrector coefficient and moment-chain replay','action/tail and source/form review'])
        save();print(json.dumps({k:v for k,v in r.items() if k not in ('inputs','joint','overlap')},indent=2),flush=True)
except Exception as exc:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
