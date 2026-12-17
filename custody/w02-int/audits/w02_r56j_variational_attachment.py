"""R5.6j: conditional finite variational comparator attachment.
Checks free noncommuting identities and exact scalar allowance reconciliation.
Not a proof of source-form hypotheses or a dense contraction replay.
"""
import hashlib,json,re,sys,subprocess,tempfile,zipfile,shutil,io
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
base=Path('custody/w02-int');out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
result={'status':'INCOMPLETE','scope':'conditional variational identity and exact scalar enclosure ledger reconciliation; source hypotheses retained','promotion':'WITHHELD','standing_conditional_index':202,'parities':{}}
def save():(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def get(c,p):
    if subprocess.run(['git','cat-file','-e',c+'^{commit}'],capture_output=True).returncode:
        subprocess.run(['git','fetch','--no-tags','--depth=1','origin',c],check=True)
    return subprocess.check_output(['git','show',c+':'+str(p)])
def root(n):return isqrt(n)+(isqrt(n)**2<n)
def filehash(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def line(t,p):
    v=re.findall(p,t,re.M);assert len(v)==1,(p,v);return v[0]
# Free algebra on typed-by-inspection words, with real scalar coefficients.
class P:
    def __init__(self,d):self.d={k:F(v) for k,v in d.items() if v}
    @staticmethod
    def of(a):return a if isinstance(a,P) else P({():F(a)})
    def __add__(self,b):
        d=self.d.copy()
        for k,v in P.of(b).d.items():d[k]=d.get(k,F(0))+v
        return P(d)
    __radd__=__add__
    def __neg__(self):return P({k:-v for k,v in self.d.items()})
    def __sub__(self,b):return self+-P.of(b)
    def __mul__(self,b):
        d={}
        for k,v in self.d.items():
            for j,w in P.of(b).d.items():d[k+j]=d.get(k+j,F(0))+v*w
        return P(d)
    __rmul__=__mul__
    def star(self):
        return P({tuple(star_name(x) for x in reversed(k)):v for k,v in self.d.items()})
def star_name(x):return x if x in ('M','H','K') else (x[:-1] if x.endswith('*') else x+'*')
def var(x):return P({(x,):1})
def sym(x):return (x+x.star())*F(1,2)
def eq(a,b):assert not (a-b).d,(a-b).d
save()
try:
    i=(base/'r56i-ax-bb-range-contracts/result.json').read_bytes()
    assert blob(i)=='69ec6e9fa914cd94031f64a39c5170344c9bce6e'
    assert json.loads(i)['status']=='PASS_CONDITIONAL_AX_BB_SCALAR_RANGE_CONTRACTS'
    h=json.loads((base/'r56h-guarded-witness-admission/result.json').read_text())
    assert h['status']=='PASS_GUARDED_WITNESS_ADMISSION_AND_SCALAR_RECOMPOSITION'
    prev=json.loads((base/'r56d-helper-terminal/result.json').read_text())
    assert prev['status']=='PASS_LITERAL_INPUT_AND_HELPER_ARCHIVE_AUDIT_WITH_OPEN_TERMINAL_EDGES'
    pins={
      'r54d-input-custody/sources/BB/CR-INT-T1D-AY.md':'cab31c972591ab0d6cb74498705bda35579eab6e',
      'r54d-input-custody/sources/BB/CR-INT-T1D-AZ.md':'463a1b47c171625e4c0eaac0b801bb0720c4d0b5',
      'r54d-input-custody/sources/BB/CR-INT-T1D-BA.md':'322aefbc50b0cf43236b250cc61b462988ea90c8',
      'r54d-input-custody/sources/BB/CR-INT-T1D-BB.md':'315b81daee961670eea7cfba9d4b54205f6a10c5',
      'r54d4c1-metric-lineage/sources/BD/CR-INT-T1D-BD.md':'9ad38a1f3303fcdfe754b3a1ca2f6f80bacb0a19',
      'r54d4c1-metric-lineage/sources/BI/CR-INT-T1D-BI.md':'9ad89aaec5a898c1ff23557e74c66d9e910da098',
      'r54d-input-custody/sources/BJ/CR-INT-T1D-BJ.md':'1a9168ea5104d67b25c849b89066a64f152ced00'}
    for path,pin in pins.items():assert blob((base/path).read_bytes())==pin,path
    result['source_notes']=pins
    c=F(8,35);S=2**26;U=2**21;r=960
    assert F(24,5)/21==c and F(24,5)/(441*c)==F(1,21) and F(24,5)**2/(441*c)==c
    M,H,C,V,Y,Z,Fp,G,K=map(var,('M','H','C','V','Y','Z','F','G','K'))
    Ev=H*V-C.star();Ey=H*Y-G.star()
    Bv=M-C*V-V.star()*C.star()+V.star()*H*V
    L=Fp-G*V+Y.star()*Ev;Q=G*Y+Y.star()*G.star()-Y.star()*H*Y
    De=K-c*Q;Vp=V-c*Y*Z
    X=Fp-G*Vp
    expanded=M-C*Vp-Vp.star()*C.star()+Vp.star()*H*Vp-c*(X.star()*Z+Z.star()*X)+c*Z.star()*K*Z
    eq(expanded,Bv-c*(L.star()*Z+Z.star()*L-Z.star()*De*Z))
    eq(Bv,M-sym(C*V)+sym(V.star()*Ev))
    eq(L,Fp-Y.star()*C.star()+Ey.star()*V)
    eq(Q,sym(G*Y)-sym(Y.star()*Ey))
    result['noncommuting_identities']={'joint_trial':True,'base':True,'cross':True,'metric':True,'normalization':True}
    arcs=Path('custody/T1D-archives/parts')
    for p,par,commit,pin,n,m,ridge,em,bipin in [
        (0,'even','dc35fe371588cbd9e888291f87e98caac7329449','31a7a80100eb71270858f85a5bf7428b6a8cb698',12619,5080,1024,F(2711,S),'649b2ff7d909fa85bb3319489a25d236fb9285fb9c08f42e0f8240ff0e0291e9'),
        (1,'odd','d16f4e8205e624c67b08996a13be08c23b95b376','93325c11be252fc0e7e1beb16e93d26ef4a59854',12811,5143,512,F(1291,16777216),'184ea2bf757fd6f85958ac5e8df296c207cf73115e65bb91d6de9686852a8d7c')]:
        path=base/'r56g-guarded-comparator'/par
        raw=get(commit,path/'result.json');assert blob(raw)==pin
        receipt=json.loads(raw);assert receipt['status']=='PASS_GUARDED_PROPOSAL_FROZEN_COMPLEMENT_REPLAY'
        for name in ('bi_schur.py','r435_frozen_basis.py','az_base.py'):
            assert hashlib.sha256(get(commit,path/name)).hexdigest()==receipt['source_hashes'][name]
        logs={name:get(commit,path/(name+'.log')).decode() for name in ('az_base','bi_schur','bi_prebuild','bi_finish','r435_frozen_basis')}
        a,b,d,e=map(F,line(logs['bi_schur'],r'^BA inputs \d+ \d+ \d+ ef (\S+) eg (\S+) eh (\S+) rho (\S+)'))
        ef,eg,eh,rho=a,b,d,e
        nv=F(line(logs['az_base'],r'^AZ V norm (\S+) '))
        grid,ev=map(F,line(logs['az_base'],r'^AZ base grid residual (\S+) true residual (\S+) '))
        eta=F(line(logs['az_base'],r'^AZ base enclosed (\S+) '))
        assert ev==grid+eh*nv+rho
        assert eta==em+rho*nv+nv*ev+F(m,S)
        ny=F(line(logs['bi_schur'],r'^BA Y norm (\S+) '))
        errE=eh*ny+eg+F(root(n*r),S)
        el,eqy=map(F,line(logs['bi_prebuild'],r'^BE prebuild PASS L (\S+) \S+ Q (\S+) '))
        assert el==ef+ny*rho+errE*nv+2*F(root(r*m),S)
        assert eqy==eg*ny+ny*errE+4*F(r,S)
        el2,ed,eq2=map(F,line(logs['bi_finish'],r'^BB joint effective metric errors L (\S+) \S+ D (\S+) \S+ Q (\S+) '))
        assert (el,eqy)==(el2,eq2)
        # Independently recompute etaK from archived literal endpoints, not
        # from the reported D allowance. Reject INT64_MIN before abs.
        with tempfile.TemporaryDirectory() as tmp:
            archive=Path(tmp)/'BI.zip';parts=sorted((arcs/f'CR-INT-T1D-BI-{par}-projected-checkpoint.zip').glob('part-*.bin'));assert parts
            with archive.open('wb') as f:
                for part in parts:
                    with part.open('rb') as g:shutil.copyfileobj(g,f)
            assert filehash(archive)==bipin
            with zipfile.ZipFile(archive) as z:metric=z.read(f'bb_metric_{p}.npz')
            assert hashlib.sha256(metric).hexdigest()==prev['parities'][par]['literal_inputs']['metric']['sha256']
            with np.load(io.BytesIO(metric),allow_pickle=False) as f:
                lo,hi=f['Klo'],f['Khi'];den=int(f['scale'])
                assert den==10**9 and lo.dtype==hi.dtype==np.int64 and lo.shape==hi.shape==(r,r)
                assert np.all(lo<=hi)
                cap=max(-int(lo.min()),int(lo.max()),-int(hi.min()),int(hi.max()))
                assert cap*S<2**63
                lo=lo*S//den;hi=-((-hi*S)//den)
                cap=max(-int(lo.min()),int(lo.max()),-int(hi.min()),int(hi.max()))
                assert 2*cap*r<2**63
                mid=(lo+hi)//2;etaK=F(int(np.maximum(mid-lo,hi-mid).sum(1,dtype=np.int64).max()),S)
                assert np.array_equal(mid,mid.T)
        assert ed==etaK+c*eqy+F(r,S)
        margin=F(1,ridge)-ed;assert margin>0
        fixed=F(line(logs['r435_frozen_basis'],r'^BB fixed matrix error (\S+) '))
        young=c*el*el/margin
        nz=((fixed-eta-F(m,S)-young)/c-F(4*m,S))/F(root(r*m),S)
        assert nz>=0 and (nz*U).denominator==1
        assert fixed==eta+c*(F(4*m,S)+nz*F(root(r*m),S))+young+F(m,S)
        # nz is inferred, not independently verified by these scalar checks.
        pe=F(line(logs['r435_frozen_basis'],r'^BJ pole correction enclosure error (\S+) '))
        const=F(0)
        if not p:
            ce,diag=map(F,line(logs['r435_frozen_basis'],r'^BJ constant cross error (\S+) \S+ diagonal (\S+)'))
            const=ce+abs(diag-F(int(diag*S),S))
        terminal_eta=fixed+const+pe
        for name in ('exceptional-replay.npz',f'pole_correction_{ridge}.npz'):
            raw=get(commit,path/name);assert hashlib.sha256(raw).hexdigest()==receipt['output_hashes'][name]
            with np.load(io.BytesIO(raw),allow_pickle=False) as f:
                assert F(str(f['eta']))==terminal_eta
                if name.startswith('pole'):assert F(str(f['pe']))==pe
                else:assert F(str(f['beta']))==F(h['parities'][par]['beta'])
        beta=F(h['parities'][par]['beta']);mu=F(17 if not p else 53,10000)
        assert beta<1-2*mu
        result['parities'][par]={'source_receipt':commit,'base_enclosure':str(eta),'surplus_residual':str(ev),'Y_grid_error':str(errE),'L_error':str(el),'Q_error':str(eqy),'independent_metric_error':str(etaK),'D_error':str(ed),'ridge_margin':str(margin),'Young_allowance':str(young),'implied_nz_not_independently_verified':str(nz),'fixed_error':str(fixed),'constant_error':str(const),'pole_error':str(pe),'terminal_eta':str(terminal_eta),'beta':str(beta),'physical_margin':str((1-beta)/2),'local_codimension':h['parities'][par]['exceptional_dimension']}
        save()
    assert sum(x['local_codimension'] for x in result['parities'].values())==240
    result.update(status='PASS_CONDITIONAL_VARIATIONAL_IDENTITIES_AND_SCALAR_LEDGER',local_BK_codimension=240,remaining=['source lower comparison and AQ/AS/AW input semantics','independent pole pairing enclosure and original metric lineage','trial norm and other dynamic acceptance-path attachment beyond scalar reconciliation','exceptional-sector reduction to 202 and source/form lift/action chain','Lean certification'])
    save()
except Exception as exc:result.update(status='FAILED',error=repr(exc));save();raise
