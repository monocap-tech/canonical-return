"""Static arithmetic and dynamic-boundary inventory. This is not a call-graph proof."""
import ast, hashlib, json, subprocess, sys
from pathlib import Path
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
base='custody/w02-int/'
parents=[
 base+'r53b-comparator-inventory/sources',
 base+'r54d-input-custody/sources',
 base+'r54d4c1-metric-lineage/sources',
 'custody/ee/generated/sources/cr_int_t1d_bq',
 'custody/ef/generated/head-sources',
]
names=['w02_r437_trial_quotient_rank.py','w02_r437a_quotient_rank_repair.py','w02_r438_bo_lift_replay.py','w02_r439_normalization.py','w02_r440_even_radius.py','w02_r441_corrector_replay.py','w02_r442_historical_correctors.py','w02_r442_reconcile_receipts.py','w02_r443_initial_correctors.py','w02_r444_even_receiver.py','w02_r444_odd_receiver.py','w02_r445_structured_tails.py','w02_r445b_finite_action.py','w02_r446b_census_and_hashes.py','w02_r446c_terminal_transport.py','w02_r447_terminal_admission.py','w02_r429_even_replay.py','w02_r33b_replay.py','w02_r51_even_continuous_exact.py','w02_r52_odd_continuous_exact.py','w02_r53a_physical_gram_exact.py','w02_r53b_exact_comparator.py','r53b_checked_product.py','w02_r54d4a_pole_replay.py','w02_r54d4b_aq_as_replay.py','w02_r54d4c2_metric_refinement.py','w02_r55_assumption_ledger.py']
files={Path(base+'audits')/n for n in names}
files.update(Path(base+'r419-even-capacity')/n for n in ['bq_corrector.py','bn_energy.py'])
for d in parents:
    assert Path(d).is_dir(),d
    files.update(Path(d).rglob('*.py'))
r={'status':'INCOMPLETE','scope':'syntactic inventory of terminal replay roots and recovered helper source pool; not exhaustive runtime reachability or proof of arithmetic soundness','standing_conditional_index':202,'files':[],'totals':{},'parse_failures':[]}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest()
def name(n):
    if isinstance(n,ast.Name):return n.id
    if isinstance(n,ast.Attribute):return name(n.value)+'.'+n.attr
    return ''
save()
try:
 for f in sorted(files):
    b=f.read_bytes();pin=git('rev-parse','HEAD:'+f.as_posix());assert blob(b)==pin
    a={'path':f.as_posix(),'blob':pin,'sha256':hashlib.sha256(b).hexdigest(),'role':'replay_root_or_direct_helper' if f.parts[:3]==('custody','w02-int','audits') or 'r419-even-capacity' in f.parts else 'recovered_source_pool','sites':[]}
    r['files'].append(a)
    try:t=ast.parse(b,filename=str(f))
    except SyntaxError as e:
        r['parse_failures'].append({'path':str(f),'error':str(e)});continue
    for node in ast.walk(t):
        kinds=[];expr=''
        if isinstance(node,(ast.Import,ast.ImportFrom)):
            kinds.append('import');expr=ast.unparse(node)
        elif isinstance(node,ast.BinOp) and isinstance(node.op,ast.MatMult):
            kinds.append('matmul');expr=ast.unparse(node)
        elif isinstance(node,ast.AugAssign) and isinstance(node.op,ast.MatMult):
            kinds.append('matmul');expr=ast.unparse(node)
        elif isinstance(node,ast.Call):
            n=name(node.func);leaf=n.split('.')[-1];expr=ast.unparse(node)
            if leaf in ('exec','eval','compile','__import__','import_module') or n.startswith('subprocess.') or leaf in ('runpy','run_path'):kinds.append('dynamic_boundary')
            if leaf in ('float','float64','float32','rint','round','isfinite','eigh','eigvalsh','svd','pinv','inv','solve','cho_factor','cho_solve','cg','fft','ifft','dct','idct','njit','jit','prange'):kinds.append('numeric_review')
            if leaf in ('exact_dot','split','checked_product','dot','matmul','einsum','tensordot','gram','qnorm','square_bound','norm_bound'):kinds.append('product_or_bound')
            if leaf in ('astype','array','asarray','zeros','empty','full','eye','arange','sum','add','open_memmap','vectorize') and (leaf=='astype' or any(x in expr for x in ('dtype','int64','int32','uint8','object','float'))):kinds.append('dtype_or_accumulation')
        elif isinstance(node,ast.Assert):
            kinds.append('assertion');expr=ast.unparse(node.test)
        if kinds:
            a['sites'].append({'line':node.lineno,'end_line':getattr(node,'end_lineno',node.lineno),'kinds':kinds,'expression':expr[:1000]})
            for k in kinds:r['totals'][k]=r['totals'].get(k,0)+1
    a['sites'].sort(key=lambda x:(x['line'],x['end_line'],x['kinds']))
 r['source_files']=len(files);r['unique_blobs']=len({x['blob'] for x in r['files']});r['site_count']=sum(len(x['sites']) for x in r['files'])
 r['status']='PASS_STATIC_INVENTORY_WITH_OPEN_REACHABILITY' if not r['parse_failures'] else 'PARTIAL_STATIC_INVENTORY_PARSE_FAILURES'
 r['remaining']=['Resolve executed prefixes, archive variants and patched generated scripts against native command receipts.','Classify candidate arithmetic sites by actual acceptance dataflow and prove fixed-width bounds.','Do not treat presence of historical float or exact_dot sites as proof of uncovered acceptance.']
 save()
 assert not r['parse_failures'],r['parse_failures']
except Exception as e:r.update(status='FAILED',error=repr(e));save();raise
