"""R5.6f: exact scalar AX phase premises and proposal-witness inventory.
No dense matrix reconstruction or spectral proposal solve.
"""
import hashlib,json,sys,subprocess
from fractions import Fraction as F
from math import factorial,isqrt
from pathlib import Path
base=Path('custody/w02-int');out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','scope':'independent rational AX seed/range premises and pinned terminal proposal-custody census; no full analytic or runtime certification','standing_conditional_index':202,'proposals':{}}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def gitread(c,p):
    if subprocess.run(['git','cat-file','-e',c+'^{commit}'],capture_output=True).returncode:
        subprocess.run(['git','fetch','--no-tags','--depth=1','origin',c],check=True)
    return subprocess.check_output(['git','show',c+':'+str(p)])
def ceil(x):return -((-x.numerator)//x.denominator)
def logsmall(q):
    assert 1<=q<=2
    z=(q-1)/(q+1)
    v=sum((2*z**(2*j+1)/(2*j+1) for j in range(45)),F(0))
    return v,v+2*z**91/(91*(1-z*z))
def logn(n):
    k=n.bit_length()-1
    a,b=logsmall(F(n,2**k));c,d=logsmall(F(2))
    return a+k*c,b+k*d
def atan(x,N):
    s=sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(N)),F(0))
    t=s+(-1)**N*x**(2*N+1)/(2*N+1)
    return min(s,t),max(s,t)
save()
try:
    prev=json.loads((base/'r56e-receipt-terminal/result.json').read_text())
    assert prev['status']=='PASS_RECEIPT_TERMINAL_RANGES_WITH_OPEN_PROPOSAL_CONVERSION'
    helpers=json.loads((base/'r56d-helper-terminal/result.json').read_text())
    assert helpers['status']=='PASS_LITERAL_INPUT_AND_HELPER_ARCHIVE_AUDIT_WITH_OPEN_TERMINAL_EDGES'
    G=10**9;D=10**14;R=8192;N=56_000_000
    aa,ab=atan(F(1,5),30);ba,bb=atan(F(1,239),12)
    pl,ph=16*aa-4*bb,16*ab-4*ba
    pl=F(pl*10**15//1,10**15)
    assert 3<pl<ph<F(22,7)
    assert F(636619772,G)<2/ph<=2/pl<F(636619773,G)
    pp={}
    for p in range(2,55):
        if all(p%d for d in range(2,isqrt(p)+1)):
            n=p
            while n<=54:pp[n]=p;n*=p
    assert len(pp)==24
    seeds=[];weights=[]
    # Independent scalar reconstruction; no AX implementation is imported.
    for n,p in sorted(pp.items()):
        l,h=logn(n);a,b=logn(p);rt=isqrt(n*10**40)
        assert rt*rt<=n*10**40<(rt+1)**2
        wl=a*10**20*G//(rt+1);wh=ceil(b*10**20*G/rt)
        assert 0<=wl<=wh<=G
        ll=(4-h)*G//1;lh=ceil((4-l)*G)
        assert 0<=ll<=lh<=4*G
        weights.append({'n':n,'weight_lo':wl,'weight_hi':wh,'length_lo':ll,'length_hi':lh})
        for m in (1,R):
            al,ah=l*F(m,8),h*F(m,8);k=((al+ah)/2+1)//2
            al-=2*k;ah-=2*k
            products=(al*pl,al*ph,ah*pl,ah*ph);lo,hi=min(products),max(products)
            mid=(lo+hi)/2;rad=(hi-lo)/2;z=F(mid*10**20//1,10**20);rad+=abs(z-mid)
            assert abs(z)<4
            pair=[]
            for odd in (0,1):
                poly=sum(((-1)**j*z**(2*j+odd)/factorial(2*j+odd) for j in range(24)),F(0))
                err=abs(z)**(48+odd)/factorial(48+odd)+rad
                v=int((poly*D+F(1,2))//1)
                assert abs(F(v,D)-poly)+err<F(1,D)
                pair.append(v)
            seeds.append({'n':n,'stride':m,'c':pair[0],'s':pair[1]})
    assert len(seeds)==48
    # Euclidean error e_{k+1} <= (1+2/D)e_k+4/D.
    # For e_k <= 8k/D and k<=R, next <= 8(k+1)/D.
    assert 16*R<=4*D and N//R<R
    e=F(8*R,D)
    phase_error=2*e+e*e+F(2,G)
    assert phase_error<F(4,G)
    r['AX_scalar_premises']={'prime_powers':len(pp),'seed_pairs':len(seeds),'seed_components':2*len(seeds),'seeds':seeds,'weights':weights,'phase_error_upper':str(phase_error),'target':'4/1000000000','phase_grid_abs_cap':G+4,'proof_scope':'conditional on rational log/atan series, Taylor remainder, unit-circle recurrence and source attachment; analytic proof not machine formalized'}
    save()
    for par,c,pin,ridge in [('even','a1c316f3a57487cb5ebbc9c583cf4b1a0667beab','209065d2bd89bb84162e19d76a269b8e64e45f2a',1024),('odd','cfb0af4b9f2727c12dd8824091c466266b4ddae5','0b8582b32d40efcef2e7bd040528b2e534bfdbbd',512)]:
        path=base/'r53b-exact-comparator'/par
        raw=gitread(c,path/'result.json');assert blob(raw)==pin
        rec=json.loads(raw);assert rec['status']=='PASS_INTEGER_FROZEN_COMPLEMENT_REPLAY'
        src=gitread(c,path/'r435_frozen_basis.py');assert sha(src)==rec['source_hashes']['r435_frozen_basis.py']
        names=subprocess.check_output(['git','ls-tree','-r','--name-only',c,'--',str(path)],text=True).splitlines()
        outputs={}
        for n,h in rec['output_hashes'].items():
            b=gitread(c,path/n);assert sha(b)==h
            outputs[n]=h
        assert b'Q=np.rint(vec[:,:k]*Qs).astype(np.int64)' in src
        assert b'lam=np.rint(ev[:k]*S).astype(np.int64)' in src
        assert b'res=split_dot(M,Q)-Q*lam' in src
        assert b'Zi=np.rint(Zv*Zs).astype(np.int64)' in src
        a={'receipt_commit':c,'terminal_source_sha256':sha(src),'committed_file_inventory':names,'authenticated_output_hashes':outputs,'lambda_abs_cap':prev['parities'][par]['ranges']['lambda_abs_sufficient_cap'],'standalone_Q_or_lambda_artifacts':[x for x in names if Path(x).name in ('Q.npy','lam.npy','lambda.npy','proposal.npz','terminal-proposal.npz')]}
        # Confirm actual retained NPZ fields, not inferred from filenames.
        import numpy as np,io
        a['retained_fields']={}
        for n in outputs:
            with np.load(io.BytesIO(gitread(c,path/n)),allow_pickle=False) as f:a['retained_fields'][n]=f.files
        a['lambda_witness_status']='OPEN_NO_Q_LAMBDA_FIELDS_IN_RETAINED_OUTPUTS' if not any(x in ('Q','lam','lambda') for v in a['retained_fields'].values() for x in v) and not a['standalone_Q_or_lambda_artifacts'] else 'REVIEW_AVAILABLE_WITNESS'
        r['proposals'][par]=a
        save()
    r['status']='PASS_AX_SCALAR_PREMISES_AND_PROPOSAL_CENSUS_WITH_OPEN_LAMBDA'
    r['remaining']=['actual Q/lambda witness or guarded terminal replay; no inference from exact eigenvalue bound alone','full AX/BB enclosure and dynamic source review','independent mathematical verification and Lean']
    save()
except Exception as e:r.update(status='FAILED',error=repr(e));save();raise
