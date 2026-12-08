"""R5.3b source census. Authenticate archive bytes, extract Python source,
locate integer contraction and floating proposal interfaces. No arithmetic
acceptance inferred from the inventory alone."""
import ast,hashlib,json,re,sys,tempfile,zipfile
from pathlib import Path
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
arc=root/'custody/T1D-archives/parts'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
r={'status':'INCOMPLETE','scope':'authenticated historical comparator source census; no numerical acceptance','archives':{},'sources':[],'promotion':'NO_NEW_RANK_CLAIM','standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
save()
try:
    with tempfile.TemporaryDirectory() as tmp:
        for tag,pin in [('BA','82b22301416f6c99c6682a1b8f5cb3d6ff7ab3bd'),('BD','9338ddf46e24310e257190b6ea0ffa09fe9c8805'),('BI','607c09bcf342690c305ebb2e5902d167d380e403'),('BK','805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac')]:
            parts=sorted((arc/f'CR-INT-T1D-{tag}-reproducibility.zip').glob('part-*.bin'));assert parts
            f=Path(tmp)/f'{tag}.zip'
            with f.open('wb') as dst:
                for part in parts:dst.write(part.read_bytes())
            if tag=='BK':
                with f.open('rb') as stream:digest=hashlib.file_digest(stream,'sha256').hexdigest()
            else:
                assert len(parts)==1;digest=blob(f.read_bytes())
            assert digest==pin,(tag,digest)
            r['archives'][tag]={'pin':pin,'parts':len(parts),'python_members':0}
            with zipfile.ZipFile(f) as z:
                names=[x for x in z.namelist() if x.endswith('.py')]
                assert len(names)==len(set(names)) and names
                for name in sorted(names):
                    path=Path(name);assert not path.is_absolute() and '..' not in path.parts
                    raw=z.read(name);src=raw.decode('utf-8');dest=out/'sources'/tag/path
                    dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
                    tree=ast.parse(src);lines=src.splitlines()
                    calls=[];defs=[];matmul=[];dynamic=[]
                    for node in ast.walk(tree):
                        if isinstance(node,(ast.FunctionDef,ast.AsyncFunctionDef)) and re.search(r'dot|gram|norm_bound|square_bound',node.name):
                            defs.append({'name':node.name,'line':node.lineno,'end':node.end_lineno})
                        elif isinstance(node,ast.BinOp) and isinstance(node.op,ast.MatMult):
                            matmul.append({'line':node.lineno,'text':lines[node.lineno-1].strip()})
                        elif isinstance(node,ast.Call):
                            func=ast.unparse(node.func)
                            if re.search(r'(^|\.)(exact_dot|split_dot|dot|matmul|gram|square_bound|norm_bound|einsum|solve|eigh|eigvalsh|svd|astype)$',func):
                                if func.endswith('astype') and not any('float' in ast.unparse(x) for x in node.args):continue
                                calls.append({'line':node.lineno,'function':func,'text':lines[node.lineno-1].strip()})
                            if func in ('exec','eval','compile','__import__'):dynamic.append({'line':node.lineno,'text':lines[node.lineno-1].strip()})
                    r['sources'].append({'archive':tag,'member':name,'sha256':sha(raw),'git_blob':blob(raw),'definitions':defs,'matmul':matmul,'calls':calls,'dynamic':dynamic})
                    r['archives'][tag]['python_members']+=1
            save()
        # Ensure the exact runtime entry points from R4.35 are present.
        by={(x['archive'],x['member']):x for x in r['sources']}
        for tag in ('BA','BD'):
            for n in ('az_prepare.py','az_fast_gram.py','az_spotcheck.py','az_solve.py','az_base.py','az_cross_checkpoint.py','au_exterior.py'):
                assert (tag,n) in by,(tag,n)
        for p in ('even','odd'):
            for n in ('bi_schur.py','bi_prebuild.py','bi_finish.py'):assert ('BI',p+'/'+n) in by
            assert ('BK',p+'/bk_basis.py') in by
        assert ('BK','pole_update.py') in by
        r.update(status='PASS_COMPARATOR_SOURCE_INVENTORY',source_count=len(r['sources']),exact_dot_definitions=sum(len(x['definitions']) for x in r['sources']),matmul_sites=sum(len(x['matmul']) for x in r['sources']),dynamic_sites=sum(len(x['dynamic']) for x in r['sources']),remaining=['classify reachable dot calls and distinguish proposals from acceptance','implement checked integer comparator contractions and validate performance','replay frozen basis threshold'])
        save();print(r['status'],r['source_count'],r['matmul_sites'],flush=True)
except Exception as exc:
    import traceback
    r.update(status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
