"""R5.6h: independent postflight of guarded proposal evidence and scalar terminal.
No new eigensolve or dense contraction replay. Admission limited to custody,
guarded proposal conversion and inherited receipt arithmetic.
"""
import hashlib,json,subprocess,sys,tempfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
base=Path('custody/w02-int');out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','scope':'guarded proposal witness admission and exact terminal scalar recomposition under inherited enclosure model','promotion':'WITHHELD','standing_conditional_index':202,'parities':{}}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def get(c,p):
    if subprocess.run(['git','cat-file','-e',c+'^{commit}'],capture_output=True).returncode:
        subprocess.run(['git','fetch','--no-tags','--depth=1','origin',c],check=True)
    return subprocess.check_output(['git','show',c+':'+str(p)])
def materialize(c,p,dst,h):
    with dst.open('wb') as f:subprocess.run(['git','show',c+':'+str(p)],stdout=f,check=True)
    with dst.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==h
def mx(a):return max(-int(a.min()),int(a.max()))
def exact_col_squares(a):
    n,k=a.shape;assert mx(a)**2*n<2**63
    v=np.zeros(k,dtype=np.int64)
    for i in range(0,n,128):
        x=a[i:i+128].astype(np.int64);v+=np.sum(x*x,axis=0,dtype=np.int64)
    return int(v.max())
def normalized(ds):return [{k:v for k,v in x.items() if k!='seconds_diagnostic'} for x in ds]
save()
try:
    prev=json.loads((base/'r56e-receipt-terminal/result.json').read_text())
    census=json.loads((base/'r56f-ax-proposal-census/result.json').read_text())
    assert prev['status']=='PASS_RECEIPT_TERMINAL_RANGES_WITH_OPEN_PROPOSAL_CONVERSION'
    assert census['status']=='PASS_AX_SCALAR_PREMISES_AND_PROPOSAL_CENSUS_WITH_OPEN_LAMBDA'
    with tempfile.TemporaryDirectory() as tmp:
        for par,c,pin,old,oldpin,N,k,mu,ridge in [
            ('even','dc35fe371588cbd9e888291f87e98caac7329449','31a7a80100eb71270858f85a5bf7428b6a8cb698','a1c316f3a57487cb5ebbc9c583cf4b1a0667beab','209065d2bd89bb84162e19d76a269b8e64e45f2a',5081,4960,F(17,10000),1024),
            ('odd','d16f4e8205e624c67b08996a13be08c23b95b376','93325c11be252fc0e7e1beb16e93d26ef4a59854','cfb0af4b9f2727c12dd8824091c466266b4ddae5','0b8582b32d40efcef2e7bd040528b2e534bfdbbd',5143,5024,F(53,10000),512)]:
            p=base/'r56g-guarded-comparator'/par;op=base/'r53b-exact-comparator'/par
            raw=get(c,p/'result.json');assert blob(raw)==pin
            oldraw=get(old,op/'result.json');assert blob(oldraw)==oldpin
            a,b=json.loads(raw),json.loads(oldraw)
            assert a['status']=='PASS_GUARDED_PROPOSAL_FROZEN_COMPLEMENT_REPLAY' and b['status']=='PASS_INTEGER_FROZEN_COMPLEMENT_REPLAY'
            assert a['promotion']==b['promotion']=='WITHHELD'
            for field in ('base_checkpoint_hashes','grid_hashes','carrier_checkpoint','comparator_reconstruction','frozen_complement','integer_dot_count','commands','prior_beta','standing_conditional_index'):
                assert a[field]==b[field],field
            assert normalized(a['integer_dot_receipts'])==normalized(b['integer_dot_receipts'])
            assert len(a['integer_dot_receipts'])==a['integer_dot_count']==(281 if par=='even' else 245)
            for d in a['integer_dot_receipts']:
                x,y,z=map(int,(d['a'],d['b'],d['absolute_bound']))
                assert x>=0 and y>=0 and x*y<2**106 and z==isqrt(x*y)
            files={}
            for name,h in a['output_hashes'].items():
                dst=Path(tmp)/name;materialize(c,p/name,dst,h);files[name]=dst
                if name!='terminal-proposal.npz':assert h==b['output_hashes'][name]
            assert set(files)=={'terminal-proposal.npz','exceptional-replay.npz',f'pole_correction_{ridge}.npz'}
            for name in ('r435_frozen_basis.py','bi_schur.py'):
                s=get(c,p/name)
                assert hashlib.sha256(s).hexdigest()==a['source_hashes'][name]
                if name=='r435_frozen_basis.py':
                    for guard in (b'np.all(np.isfinite(Zround))',b'np.all(np.isfinite(Qround))',b'np.all(np.isfinite(lround))',b'assert qm*lm+dm<2**63'):
                        assert guard in s
                else:assert b'np.all(np.isfinite(Yround))' in s
            d=[x for x in a['integer_dot_receipts'] if x['script']=='r435_frozen_basis.log']
            gram,mq,eg,cross=d[-4:]
            e=N-k
            assert [x['shape'] for x in d[-4:]]==[[k,N,k],[N,N,k],[e,N,e],[k,N,e]]
            with np.load(files['terminal-proposal.npz'],allow_pickle=False) as f:
                Q,lam=f['Q'],f['lam'];S,Qs=int(f['S']),int(f['Qs'])
                assert Q.dtype==np.int32 and lam.dtype==np.int64 and Q.shape==(N,k) and lam.shape==(k,)
                assert (S,Qs,int(f['k']),int(f['parity']))==(2**26,2**23,k,int(par=='odd'))
                q,l=mx(Q),mx(lam)
                assert q<2**31 and l<2**40
                qs=exact_col_squares(Q)
                assert qs==int(gram['a'])==int(gram['b'])==int(mq['b'])==int(cross['a'])
                assert a['proposal_witness']=={'sha256':a['output_hashes']['terminal-proposal.npz'],'Q_shape':[N,k],'Q_abs':q,'lambda_abs':l,'Qs':Qs,'S':S}
            g=a['Qlambda_residual_guard'];assert g['Q_abs']==q and g['lambda_abs']==l
            assert g['dot_abs']<=int(mq['absolute_bound'])
            assert q*l+g['dot_abs']==g['bound']<2**63
            # Use the independently authenticated Cauchy receipt instead of
            # trusting the reported actual dot maximum for this sufficient bound.
            upper=q*l+int(mq['absolute_bound']);assert upper<2**63
            assert l<=prev['parities'][par]['ranges']['lambda_abs_sufficient_cap']
            casts=a['guarded_casts'];assert set(casts)=={'V','Y','Zi','Q','lam'}
            assert casts['Q']['abs']==q and casts['lam']['abs']==l
            for n in ('Y','Zi'):assert 0<=casts[n]['abs']<2**40
            # Exact scalar recomposition from retained certificate.
            with np.load(files['exceptional-replay.npz'],allow_pickle=False) as f:
                E=f['E'];assert E.dtype==np.int32 and E.shape==(N,e) and int(f['scale'])==Qs and int(f['k'])==k and int(f['parity'])==int(par=='odd')
                es=exact_col_squares(E);assert es==int(eg['a'])==int(eg['b'])==int(cross['b'])
                delta,de,cr,rho,eps,mn,eta,beta=(F(str(f[x])) for x in ('delta','dE','cross','rho','eps','central_norm','eta','beta'))
            assert 0<=delta<1 and 0<=de<1 and 0<=rho<1 and min(cr,eps,mn,eta)>=0
            assert rho==cr/((1-delta)*(1-de))
            beta0=(1+delta)*(F(l,S)+eps)/(1-delta)
            recomposed=max(beta0,F(0))+2*rho*eps/(1-delta)+mn*rho*rho+eta
            assert recomposed==beta==F(a['frozen_complement']['beta'])<1-2*mu
            slack=(1-beta)/2-mu;assert slack==F(a['frozen_complement']['coercivity_slack'])>0
            r['parities'][par]={'guarded_receipt_commit':c,'receipt_blob':pin,'historical_receipt_commit':old,'identical_integer_dot_receipts':a['integer_dot_count'],'authenticated_output_count':len(files),'Q_shape':[N,k],'Q_abs':q,'lambda_abs':l,'Q_column_square_max':qs,'E_column_square_max':es,'Qlambda_residual_bound_from_cauchy':upper,'beta':str(beta),'required_beta':str(1-2*mu),'coercivity_slack':str(slack),'scalar_recomposition':'PASS','exceptional_dimension':e}
            save()
    r['status']='PASS_GUARDED_WITNESS_ADMISSION_AND_SCALAR_RECOMPOSITION'
    r['remaining']=['full dynamic helper closure and unreviewed historical arithmetic paths','independent AX/BB analytic enclosure review','source/form and lift/action-chain obligations','Lean certification']
    save()
except Exception as e:r.update(status='FAILED',error=repr(e));save();raise
