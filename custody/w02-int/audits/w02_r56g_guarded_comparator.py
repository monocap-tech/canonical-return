"""R4.35 regenerate missing AZ/BD and BI inverse checkpoints, then test
the literal archived BK exceptional basis against the regenerated comparator.

No historical proposal byte identity assumed. Every changed proposal is
revalidated by the archived directed arithmetic and frozen-basis gate.
No source/form or lift/action-chain admission asserted.
"""
import hashlib,json,os,subprocess,sys,zipfile,tempfile,shutil
from pathlib import Path
from fractions import Fraction as F
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]).resolve();name=sys.argv[2];p=int(name=='odd')
assert name in ('even','odd');out.mkdir(parents=True,exist_ok=True)
arcroot=root/'custody/T1D-archives/parts'
def sha(f):
    with Path(f).open('rb') as b:return hashlib.file_digest(b,'sha256').hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
r={'status':'INCOMPLETE','parity':name,'scope':'R5.6g guarded proposal reconstruction and frozen comparator replay; inherited interval/source model','promotion':'WITHHELD'}
save()
try:
    rec=(root/'custody/w02-int/r434-bk-replay-preflight/result.json').read_bytes()
    assert blob(rec)=='1b6abdc5bd1382b99d27ae3d4f0fe2455129f565'
    old=json.loads(rec);assert old['status']=='PASS_BK_FROZEN_PREFLIGHT'
    wanted=old['parities'][name]['manifest']
    tmp=tempfile.TemporaryDirectory();work=Path(tmp.name)/'work';work.mkdir()
    def single(st,pin):
        ps=sorted((arcroot/f'CR-INT-T1D-{st}-reproducibility.zip').glob('part-*.bin'))
        assert len(ps)==1 and blob(ps[0].read_bytes())==pin
        return zipfile.ZipFile(ps[0])
    az=single('BA' if p else 'BD','82b22301416f6c99c6682a1b8f5cb3d6ff7ab3bd' if p else '9338ddf46e24310e257190b6ea0ffa09fe9c8805')
    bi=single('BI','607c09bcf342690c305ebb2e5902d167d380e403')
    bkfile=Path(tmp.name)/'BK.zip'
    with bkfile.open('wb') as f:
        for x in sorted((arcroot/'CR-INT-T1D-BK-reproducibility.zip').glob('part-*.bin')):f.write(x.read_bytes())
    assert sha(bkfile)=='805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac'
    bk=zipfile.ZipFile(bkfile)
    bifile=Path(tmp.name)/'BI.zip'
    with bifile.open('wb') as f:
        for x in sorted((arcroot/f'CR-INT-T1D-BI-{name}-projected-checkpoint.zip').glob('part-*.bin')):f.write(x.read_bytes())
    assert sha(bifile)==('184ea2bf757fd6f85958ac5e8df296c207cf73115e65bb91d6de9686852a8d7c' if p else '649b2ff7d909fa85bb3319489a25d236fb9285fb9c08f42e0f8240ff0e0291e9')
    bip=zipfile.ZipFile(bifile)
    # Extract exact archive members only, into a new isolated workspace.
    for x in az.infolist():
        if not x.is_dir() and Path(x.filename).name==x.filename:
            (work/x.filename).write_bytes(az.read(x))
    for n in ('bi_schur.py','bi_prebuild.py','bi_finish.py'):
        (work/n).write_bytes(bi.read(name+'/'+n))
    for n in ('az_carr.npy',f'bb_metric_{p}.npz','bb_metric_input.npz'):
        with bip.open(n) as src,(work/n).open('wb') as dst:shutil.copyfileobj(src,dst)
        assert sha(work/n)==wanted[n]['sha256']
    # Preserve original projected checkpoint for comparison, never overwrite.
    (work/'bb_metric_input.npz').rename(work/'bb_metric_input_original.npz')
    for n in ('aq_deficits.npz','as_surplus.npz','aw_low_bounds.npz'):
        assert sha(work/n)==wanted[n]['sha256']
    frozen=Path(tmp.name)/'frozen';frozen.mkdir()
    for n in ('exceptional.npz','physical_gram.npz','physical_dictionary.npz','pole.npz',f'pole_correction_{512 if p else 1024}.npz'):
        (frozen/n).write_bytes(bk.read(name+'/'+n))
    # Use archived pole-pairing intervals, recompute projected correction for actual V,Y,Z.
    (work/'pole.npz').write_bytes((frozen/'pole.npz').read_bytes())
    (work/'pole_update.py').write_bytes(bk.read('pole_update.py'))
    # Recover original full 960-carrier ordering, not a fresh leverage proposal.
    carr=np.load(work/'az_carr.npy',allow_pickle=False);assert carr.shape==(960,) and len(set(map(int,carr)))==960
    source=work/'az_cross_checkpoint.py';code=source.read_text()
    a=code.index("    M=np.load('az_base.npz')")
    b=code.index("    ar.prepare(",a)
    code=code[:a]+"    carr=np.load('az_carr.npy');assert len(carr)==960 and len(np.unique(carr))==960\n"+code[b:]
    assert 'assert len(carr)==640' in code
    code=code.replace('assert len(carr)==640','assert len(carr)==960')
    (work/'r435_cross.py').write_text(code)
    # Original BK proof checks Q against actual M, but do not regenerate E/N.
    code=bk.read(name+'/bk_basis.py').decode()
    a="E=np.rint(vec[:,k:]*Qs).astype(np.int64);del vec"
    assert a in code
    code=code.replace(a,"E=np.load(os.environ['R435_FROZEN'],allow_pickle=False)['E'].astype(np.int64);assert E.shape==(N,N-k);del vec")
    a="exec((Path(__file__).resolve().parents[1]/'pole_update.py').read_text())"
    assert a in code
    code=code.replace(a,"exec(Path('pole_update.py').read_text())")
    code=code.replace("out/'exceptional.npz'","out/'exceptional-replay.npz'")
    (work/'r435_frozen_basis.py').write_text(code)
    # R5.3b: patch only the common arithmetic helper and the three inline
    # AZ base contractions; all source pins are from the R5.3b.1 census.
    assert sha(work/'ar_signed.py')=='2ad96e4f61f59d86449f83af12beec414ee89caa26e64e284740f0421587dc2d'
    assert sha(work/'az_base.py')==('b618724e0eb5ab09cca0d7fa37747279e7fd4192274f131a1bbcfb8f0bc9b8a6' if p else '8d3e0a281b9c71d85d8e5f8fd0e0ae4c2fa1b196ba0fa5ee6242be0d1b2c88ec')
    r['unmodified_arithmetic_source_hashes']={n:sha(work/n) for n in ('ar_signed.py','az_base.py')}
    helper=root/'custody/w02-int/audits/r53b_checked_product.py'
    shutil.copyfile(helper,work/helper.name)
    code=(work/'ar_signed.py').read_text()
    a=code.index('def exact_dot(A,B):');b=code.index('def interval_matrix(',a)
    code=code[:a]+"""from r53b_checked_product import checked_dot
def exact_dot(A,B):
    a=square_bound(A,1);b=square_bound(B,0)
    return checked_dot(A,B,a,b)

"""+code[b:]
    # Reject INT64_MIN before abs in original norm/square guards.
    for fn in ('norm_bound(A):','square_bound(A, axis):'):
        a=code.index('def '+fn);b=code.index('    assert int(np.max(np.abs(A)))',a)
        code=code[:b]+'    assert int(A.min())>-(2**63)\n'+code[b:]
    (work/'ar_signed.py').write_text(code)
    code=(work/'az_base.py').read_text()
    edits={'Vf=V.astype(float);':'Vi=np.asfortranarray(V,dtype=np.int64);',
           'dot=Vf[:,l:l+256].T@Vf':'dot=checked_dot(Vi[:,l:l+256].T,Vi,vsq,vsq)',
           'dot=hi.astype(float)@Vf':'dot=checked_dot(hi,Vi,hsq,vsq)',
           'dot=ci.astype(float)@Vf':'dot=checked_dot(ci,Vi,square_bound(ci,1),vsq)'}
    for old,new in edits.items():
        assert code.count(old)==1,old
        code=code.replace(old,new)
    assert '@Vf' not in code and 'astype(float)@' not in code
    (work/'az_base.py').write_text(code)
    # R5.6g: verify unguarded source identity against R5.6b before editing.
    parent=json.loads((root/'custody/w02-int/r56b-executed-source-range/result.json').read_text())
    assert parent['status']=='PASS_EXECUTED_SOURCE_AND_AZ_RANGE_AUDIT'
    for n,x in parent['parities'][name]['source_matches'].items():
        assert sha(work/n)==x['sha256'],n
    r['parent_source_hashes']={n:sha(work/n) for n in parent['parities'][name]['source_matches']}
    def patch(n,old,new):
        path=work/n;code=path.read_text();assert code.count(old)==1,(n,old)
        path.write_text(code.replace(old,new))
    # Y and Zi are free numerical proposals. Refuse invalid/large values before
    # conversion; no numerical solver accuracy assumption is used for acceptance.
    patch('bi_schur.py','Y=np.rint(Yf*U).astype(np.int64);del cf,hf,Yf;gc.collect()',
          """Yround=np.rint(Yf*U);assert np.all(np.isfinite(Yround)) and np.max(np.abs(Yround))<2**40
Y=Yround.astype(np.int64)
print('R56G_CAST Y int64 abs',max(-int(Y.min()),int(Y.max())),flush=True)
del Yround,cf,hf,Yf;gc.collect()""")
    patch('r435_frozen_basis.py','Zi=np.rint(Zv*Zs).astype(np.int64);del Zv',
          """Zround=np.rint(Zv*Zs);assert np.all(np.isfinite(Zround)) and np.max(np.abs(Zround))<2**40
Zi=Zround.astype(np.int64)
print('R56G_CAST Zi int64 abs',max(-int(Zi.min()),int(Zi.max())),flush=True)
del Zround,Zv""")
    patch('r435_frozen_basis.py','Q=np.rint(vec[:,:k]*Qs).astype(np.int64)',
          """Qround=np.rint(vec[:,:k]*Qs);assert np.all(np.isfinite(Qround)) and np.max(np.abs(Qround))<2**31
Q=Qround.astype(np.int64);del Qround
print('R56G_CAST Q int64/int32 abs',max(-int(Q.min()),int(Q.max())),flush=True)""")
    patch('r435_frozen_basis.py','lam=np.rint(ev[:k]*S).astype(np.int64)',
          """lround=np.rint(ev[:k]*S);assert np.all(np.isfinite(lround)) and np.max(np.abs(lround))<2**40
lam=lround.astype(np.int64);del lround
print('R56G_CAST lam int64 abs',max(-int(lam.min()),int(lam.max())),flush=True)
assert E.min()>-(2**31) and E.max()<2**31
np.savez_compressed(out/'terminal-proposal.npz',Q=Q.astype(np.int32),lam=lam,Qs=Qs,S=S,parity=p,k=k)""")
    patch('r435_frozen_basis.py','res=split_dot(M,Q)-Q*lam',
          """mq=split_dot(M,Q)
qm=max(-int(Q.min()),int(Q.max()));lm=max(-int(lam.min()),int(lam.max()));dm=max(-int(mq.min()),int(mq.max()))
assert qm*lm+dm<2**63
print('R56G_RESIDUAL_BOUND',qm,lm,dm,qm*lm+dm,flush=True)
res=mq-Q*lam;del mq""")
    # Preserve actual changed source for independent review.
    shutil.copyfile(work/'bi_schur.py',out/'bi_schur.py')
    for n in ('ar_signed.py','az_base.py',helper.name):
        shutil.copyfile(work/n,out/n)
    r['integer_product_source_hashes']={n:sha(work/n) for n in ('ar_signed.py','az_base.py',helper.name)}
    # Preserve all adapted source, original source digests and exact commands.
    for n in ('r435_cross.py','r435_frozen_basis.py'):
        shutil.copyfile(work/n,out/n)
    r['source_hashes']={n:sha(work/n) for n in ('az_prepare.py','az_fast_gram.py','az_spotcheck.py','az_solve.py','az_base.py','az_cross_checkpoint.py','r435_cross.py','bi_schur.py','bi_prebuild.py','bi_finish.py','pole_update.py','r435_frozen_basis.py')}
    r['commands']=[]
    env=os.environ.copy();env.update(OPENBLAS_NUM_THREADS='4',NUMBA_NUM_THREADS='4',BJ_PARITY=str(p),RIDGE_DENOM='512' if p else '1024',BJ_OUTPUT=str(work),R435_FROZEN=str(frozen/'exceptional.npz'),PYTHONUNBUFFERED='1')
    def run(script,*args):
        cmd=[sys.executable,script,*args];r['commands'].append(cmd[1:]);r['status']='RUNNING_'+script;save()
        print('EXEC',name,cmd[1:],flush=True)
        with (out/(script.replace('.py','')+('-'+'-'.join(args) if args else '')+'.log')).open('w') as f:
            proc=subprocess.Popen(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1)
            for line in proc.stdout:print(line,end='',flush=True);f.write(line);f.flush()
            assert proc.wait()==0,cmd
    run('az_prepare.py');run('az_spotcheck.py')
    run('az_solve.py');run('az_base.py')
    r['base_checkpoint_hashes']={n:{'actual':sha(work/n),'historical':wanted[n]['sha256'],'match':sha(work/n)==wanted[n]['sha256']} for n in ('az_V.npy','az_base.npz')}
    # Hash large reconstructed grids; original proposal identity is diagnostic only.
    r['grid_hashes']={n:sha(work/n) for n in ('az_M.npy','az_C.npy','az_H.npy')}
    historical=(root/'historical-comparator/custody/w02-int/r435-bk-reconstruction'/name/'result.json').read_bytes()
    assert blob(historical)==('8af68dcbca9c768a98c82557f1e341e9f42ba9e7' if p else 'eeb2392608cd7a9f165483f58ba6f1790f39f8a6')
    hist=json.loads(historical);assert hist['status']=='PASS_FROZEN_COMPLEMENT_REPLAY'
    assert r['grid_hashes']==hist['grid_hashes']
    r['status']='BASE_RECONSTRUCTED';save()
    run('r435_cross.py','select')
    for x in ('F','G0','G1','G2','G3'):run('r435_cross.py',x)
    run('bi_schur.py')
    n='ba_solve_checkpoint.npz';r['carrier_checkpoint']={'actual':sha(work/n),'historical':wanted[n]['sha256'],'match':sha(work/n)==wanted[n]['sha256']}
    save()
    run('bi_prebuild.py');run('bi_finish.py')
    # A changed enclosed comparator is admissible only through independent replay.
    with np.load(work/'bb_metric_input.npz',allow_pickle=False) as a,np.load(work/'bb_metric_input_original.npz',allow_pickle=False) as b:
        r['comparator_reconstruction']={'actual':sha(work/'bb_metric_input.npz'),'historical':wanted['bb_metric_input.npz']['sha256'],'literal_grid_match':{k:bool(np.array_equal(a[k],b[k])) for k in ('M','Lmat','Dmat','carr','eta','el','ed')}}
        assert np.array_equal(a['carr'],b['carr'])
    save()
    run('r435_frozen_basis.py')
    with np.load(work/'exceptional-replay.npz',allow_pickle=False) as a,np.load(frozen/'exceptional.npz',allow_pickle=False) as b:
        assert np.array_equal(a['E'],b['E']) and int(a['scale'])==int(b['scale']) and int(a['k'])==int(b['k'])
        beta=F(str(a['beta']));mu=F(53 if p else 17,10000)
        r['frozen_complement']={'beta':str(beta),'required_beta':str(1-2*mu),'coercivity_slack':str((1-beta)/2-mu),'frozen_basis_literal':'PASS','exceptional_dimension':a['E'].shape[1]}
        passed=beta<1-2*mu
    for n in ('exceptional-replay.npz',f'pole_correction_{512 if p else 1024}.npz'):
        shutil.copyfile(work/n,out/n)
    # New witness is bounded int32 Q and int64 lam; preserve in Git evidence
    # (single-file GitHub limit is 100 MiB).
    n='terminal-proposal.npz'
    assert (work/n).stat().st_size<100*1024**2
    shutil.copyfile(work/n,out/n)
    with np.load(out/n,allow_pickle=False) as f:
        assert f['Q'].dtype==np.int32 and f['lam'].dtype==np.int64
        qmax=max(-int(f['Q'].min()),int(f['Q'].max()))
        lmax=max(-int(f['lam'].min()),int(f['lam'].max()))
        assert qmax*lmax<2**63
        r['proposal_witness']={'sha256':sha(out/n),'Q_shape':list(f['Q'].shape),'Q_abs':qmax,'lambda_abs':lmax,'Qs':int(f['Qs']),'S':int(f['S'])}
    import re
    casts={}
    for log in ('bi_schur.log','r435_frozen_basis.log'):
        for line in (out/log).read_text().splitlines():
            if line.startswith('R56G_CAST '):
                _,which,dtype,_,v=line.split()
                assert which not in casts
                casts[which]={'dtype':dtype,'abs':int(v)}
            if line.startswith('R56G_RESIDUAL_BOUND '):
                _,q,l,d,b=line.split();q,l,d,b=map(int,(q,l,d,b))
                assert q==qmax and l==lmax and b==q*l+d<2**63
                r['Qlambda_residual_guard']={'Q_abs':q,'lambda_abs':l,'dot_abs':d,'bound':b}
    assert set(casts)=={'Y','Zi','Q','lam'} and 'Qlambda_residual_guard' in r
    assert casts['Q']['abs']==qmax and casts['lam']['abs']==lmax
    r['guarded_casts']=casts
    r['guarded_casts']['V']={'dtype':'int32','standing':'original az_solve finite and strict magnitude guard retained'}
    # Count actually executed integer contraction receipts, not static sites.
    import re
    dots=[]
    for log in sorted(out.glob('*.log')):
        if log.name=='reconstruction.log':continue
        for line in log.read_text().splitlines():
            if line.startswith('R53B_INT64_DOT '):
                q=re.fullmatch(r'R53B_INT64_DOT \((\d+), (\d+)\) \((\d+), (\d+)\) a (\d+) b (\d+) bound (\d+) seconds (\S+)',line)
                assert q,line
                i,k,k2,j,aa,bb,bd=map(int,q.groups()[:7])
                from math import isqrt
                assert k==k2 and aa*bb<2**106 and bd==isqrt(aa*bb)
                dots.append({'script':log.name,'shape':[i,k,j],'a':str(aa),'b':str(bb),'absolute_bound':str(bd),'seconds_diagnostic':float(q.group(8))})
    assert len(dots)>100
    r['integer_dot_receipts']=dots
    r['integer_dot_count']=len(dots)
    r['prior_beta']=hist['frozen_complement']['beta']
    r['standing_conditional_index']=202
    r.update(status='PASS_GUARDED_PROPOSAL_FROZEN_COMPLEMENT_REPLAY' if passed else 'STOP_FROZEN_MARGIN',output_hashes={n:sha(out/n) for n in ('exceptional-replay.npz',f'pole_correction_{512 if p else 1024}.npz','terminal-proposal.npz')},remaining=['independent analytical enclosure review','other historical integer acceptance kernels outside this replay','Lean certification'])
    save()
    print(r['status'],name,'integer dots',r['integer_dot_count'],'beta',r['frozen_complement']['beta'],flush=True)
    assert passed
except Exception as exc:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
