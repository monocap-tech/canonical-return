"""R4.46c: exact integer terminal checkpoint reconciliation.
Independent CRT Gram reconstruction (int64 with proved no overflow).
Does not regenerate directed FFT/shift/derivative enclosures or all historical BLAS calls.
"""
import hashlib,io,json,sys,subprocess
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
sys.set_int_max_str_digits(0)
root=Path.cwd();out=Path(sys.argv[1]).resolve();p=sys.argv[2];assert p in ('even','odd')
out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','parity':p,'promotion':'WITHHELD','checks':{},'scope':'exact terminal Gram, residual and energy assembly and actual frozen budget attachment; inherited continuous integration and historical exact-dot model remain explicit'}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def git(ref,path):return subprocess.check_output(['git','show',ref+':'+path])
def checked(raw,h,gitblob=False):
    assert (blob(raw) if gitblob else sha(raw))==h
    return raw
def npz(raw):
    with np.load(io.BytesIO(raw),allow_pickle=False) as a:return {k:a[k] for k in a.files}
def obj(a):return np.vectorize(int,otypes=[object])(a)
def exact(a):return np.vectorize(lambda x:F(str(x)),otypes=[object])(a)
def rat(a,s):return np.vectorize(lambda x:F(int(x),s),otypes=[object])(a)
def rows(a):return max(sum(abs(x) for x in row) for row in a)
def sqrtup(x,g=10**35):
    assert x>=0
    q=isqrt(x.numerator*g*g//x.denominator)
    return F(q+(F(q*q,g*g)<x),g)
def inflate(A,e):
    assert e>=0
    return A+(2*sqrtup(rows(A))*e+e*e)*np.eye(n,dtype=object)
def young(A,B):
    na=sqrtup(rows(A));nb=sqrtup(rows(B))
    eta=max(F(1,10**20),nb/max(na,F(1,10**20)))
    return (1+eta)*A+(1+1/eta)*B
def sym(a):return (a+a.T)/2
def i64(a):
    assert max(abs(int(x)) for x in a.flat)<2**62
    return a.astype(np.int64)
def prime(k):
    return k>1 and all(k%d for d in range(2,isqrt(k)+1))
def gram(A,B=None):
    if B is None:B=A
    assert A.dtype==B.dtype==np.int64 and len(A)==len(B)
    bound=len(A)*max(abs(int(x)) for x in A.flat)*max(abs(int(x)) for x in B.flat)
    # CRT product exceeds twice the absolute bound, giving unique signed integers.
    M=1;C=np.zeros((A.shape[1],B.shape[1]),dtype=object);q=2**20+1;used=[]
    while M<=2*bound:
        while not prime(q):q+=2
        assert q<2**21 and len(A)*(q-1)**2<2**63
        # int64 matrix product: all inputs nonnegative residues; EVERY partial
        # sum bounded by len(A)*(q-1)^2. No floating-point arithmetic or BLAS.
        aa=A%q;bb=B%q
        z=(aa.T@bb)%q
        assert z.dtype==np.int64 and np.all((0<=z)&(z<q))
        # Exact object-grid reconstruction, elementwise.
        C+=M*((obj(z)-C)*pow(M,-1,q)%q);M*=q
        used.append(q);q+=2
    C=np.where(C>M//2,C-M,C)
    assert max(abs(int(x)) for x in C.flat)<=bound
    assert int(C[0,0])==sum(int(a)*int(b) for a,b in zip(A[:,0],B[:,0]))
    print('exact CRT gram',A.shape,B.shape,'primes',len(used),flush=True)
    r['checks'].setdefault('CRT_grams',[]).append({'rows':len(A),'columns':[A.shape[1],B.shape[1]],'absolute_bound':str(bound),'moduli':used,'modulus_product':str(M)});save()
    return C
save()
try:
    even=p=='even';n=5 if even else 33;d=121 if even else 119
    base='8ee191f8028afa6b69b89878b2eaf1269e1f21f1'
    trref='455bb1305d7192964688bb623be3d21726c55880'
    frec=json.loads(git(trref,'custody/w02-int/r445b-full-reconciliation/result.json'))
    assert frec['status']=='PASS_BILATERAL_FINITE_ACTION_RECONCILIATION'
    fin=frec['sectors'][p]
    tailref='d18aa867cc64ca8d2b139c77470af30040cb7e8a' if even else '40fec50994b14fe8f6cade6d2eddb334de64af11'
    tail=json.loads(git(tailref,f'custody/w02-int/r445-structured-tails/{p}/result.json'))
    assert tail['status']=='PASS_ORIGINAL_STRUCTURED_TAILS'
    radref='48973185ddd5bbf491f01bb012c1319046431c21' if even else '212a534215b617cd95c0c37765cd1cb0581470ab'
    rad=json.loads(git(radref,f'custody/w02-int/r444-receiver-radii/{p}/result.json'))
    assert rad['status']=='PASS_LITERAL_RECEIVER_RADII' and rad['columns']==n
    blocks=rad['weights'];assert len(blocks)==len(fin['blocks'])+1==len(tail['blocks'])+1
    assert sum(F(x['weight']) for x in blocks)==1 and all(F(x['weight'])>0 for x in blocks)
    assert blocks[-1]['block']=='representation' and F(blocks[-1]['allowance'])==F(rad['representation_radius'])
    for a,b,w in zip(fin['blocks'],tail['blocks'],blocks[:-1]):
        assert (a['lo'],a['hi'])==(b['lo'],b['hi'])
        e=F(a['directed_error']);e0=F(a['original_error']);t=F(b['replayed_squared']);t0=F(b['original_squared']);v=F(w['allowance'])
        assert 0<=e<=e0 and 0<=t<=t0 and v>=e0 and (v-e0)**2>=t0
        assert v>=e and (v-e)**2>=t
    r['checks']['original_receiver_budgets']=len(blocks)-1;save()
    # Actual retained surplus, rank and coercivity certificates.
    sr=json.loads(git(base,'custody/w02-int/r433-surplus-attachment/result.json'))
    assert sr['status']=='PASS_SURPLUS_ATTACHMENT'
    q=sr['parities'][p];assert not q['missing'] and not q['excess'] and q['exact_matches']==q['retained']==(1890 if even else 1882)
    qr=json.loads(git(base,'custody/w02-int/r437a-quotient-rank-repair/result.json'));assert qr['status']=='PASS_BILATERAL_TRIAL_QUOTIENT_RANK' and qr['verified_ranks'][p]==n
    bkref='f97042969c00f7c1dc4850f3fe549badb726bdf7' if even else '6922d2cf2ebbb103d5dde875b2fb34920d553f07'
    bk=json.loads(git(bkref,f'custody/w02-int/r435-bk-reconstruction/{p}/result.json'))
    assert bk['status']=='PASS_FROZEN_COMPLEMENT_REPLAY' and bk['frozen_complement']['exceptional_dimension']==d
    mu=F(17 if even else 53,10000)
    assert F(bk['frozen_complement']['beta'])<1-2*mu
    r['checks']['constraint_rank']=n;r['checks']['coercivity_margin']=str(mu);r['checks']['surplus_membership']=q['retained']
    # Use the original frozen receiver and continuous response, not a new trial.
    recvref='8c40f199da27b62f2bf3dad62374d66b3a50df44' if even else '07bf6e185d81561bea8502e33b3773519b3b8f0e'
    recvpath='custody/w02-int/'+('r423-even-receiver' if even else 'r33a-receiver')+'/'
    tref=base if even else '6de0f57e81c694695cb05ba84b3487c795ed04c3'
    tpath='custody/w02-int/'+('r429-even-refined-terminal' if even else 'r33b-continuous')+'/'
    rec=json.loads(git(tref,tpath+'result.json'));assert rec['status']=='PASS' and rec['columns']==n and rec['receiver_evidence']==recvref
    rb=checked(git(recvref,recvpath+'receiver.npz'),rad['original_receiver_sha256']);v=npz(rb)
    cb=checked(git(recvref,recvpath+'trial-coordinates.npz'),rad['original_coordinates_sha256'])
    assert rec['coordinates_sha256']==rad['original_coordinates_sha256'] and F(str(v['mu']))==mu
    assert F(str(v['energy_error']))==F(rad['energy_radius'])
    proppath='custody/w02-int/r427-even-refined-inverse/inverse-proposal.npz' if even else recvpath+'inverse-proposal.npz'
    propref='7354b661dcb5786b456145780fecd1f2dfaa4685' if even else recvref
    prop=npz(checked(git(propref,proppath),rec['sampled_proposal']['response_sha256']))
    U=prop['step'];R=int(prop['step_scale']);nc=int(prop['cells']);h=F(4,nc)
    assert U.shape==(nc,n) and R==10**12 and U.dtype==np.int64
    assert nc==rec['continuous']['cell_count'] and h==F(rec['continuous']['cell_width'])
    data={}
    for f,digest in rec['averages_checkpoint']['files'].items():data[f]=checked(git(tref,tpath+f),digest)
    for f,key in [('residual-checkpoint.npz','residual_checkpoint_sha256'),('assembly-checkpoint.npz','assembly_checkpoint_sha256'),('terminal-matrix.npz','terminal_matrix_sha256')]:data[f]=checked(git(tref,tpath+f),rec[key])
    data['comparison.npz']=checked(git(tref,tpath+'comparison.npz'),rec['comparison']['output_sha256'])
    r['checks']['terminal_checkpoint_hashes']=len(data);save()
    A=npz(data['assembly-checkpoint.npz']);res=npz(data['residual-checkpoint.npz'])
    PV=npz(data['averages-PV.npz']);PS=npz(data['averages-PS.npz']);Zbar=res['Zbar']
    assert int(PV['scale'])==int(PS['scale'])==int(res['scale'])==R
    PV=PV['values'];PS=PS['values'];assert PV.shape==PS.shape==Zbar.shape==U.shape
    ePV,ePS,eZbar,nu=(F(str(res[k])) for k in ('ePV','ePS','eZbar','nu'))
    assert all(F(str(A[k]))==v0 for k,v0 in [('ePV',ePV),('ePS',ePS),('eZbar',eZbar),('nu',nu)])
    Gu=h*rat(gram(U),R*R);assert np.array_equal(Gu,exact(res['Gu'])) and nu==sqrtup(rows(Gu))
    cross=h*rat(gram(U,PV),R*R);mc=h*rat(gram(U,i64(obj(PS)+obj(Zbar))),R*R)
    assert np.array_equal(cross,exact(A['cross'])) and np.array_equal(mc,exact(A['mc']))
    PR=i64(obj(PV)-obj(PS)-obj(Zbar));Gz,Gs=exact(res['Gz']),exact(res['Gs'])
    Gr=inflate(h*rat(gram(PR),R*R),ePV+ePS+eZbar)+young(Gz,Gs)
    assert np.array_equal(Gr,exact(res['Gr']))
    Fup=2*sym(cross)-sym(mc)+nu*(2*ePV+ePS+eZbar)*np.eye(n,dtype=object)
    for k,M in [('Gu',Gu),('Gz',Gz),('Gs',Gs),('Gr',Gr),('Fup',Fup)]:assert np.array_equal(M,exact(A[k]))
    r['checks']['exact_Gram_residual_assembly']='PASS';save()
    # Independent original terminal Sylvester check with authenticated files.
    local=out/'replay-input';local.mkdir(exist_ok=True)
    for k,raw in data.items():(local/k).write_bytes(raw)
    (local/'receiver.npz').write_bytes(rb);(local/'trial-coordinates.npz').write_bytes(cb)
    (local/'result.json').write_text(json.dumps(rec))
    script='w02_r429_even_replay.py' if even else 'w02_r33b_replay.py'
    subprocess.run([sys.executable,str(root/'custody/w02-int/audits'/script),str(local/'receiver.npz'),str(local/'comparison.npz'),str(local/'result.json'),str(local/'trial-coordinates.npz')],check=True)
    import shutil
    shutil.rmtree(local)
    low=F(rec['comparison']['lower']);assert low>0
    r.update(status='PASS_TERMINAL_TRANSPORT_RECONCILIATION',rank=n,exceptional_dimension=d,residual_dimension=d-n,terminal_lower=str(low),receiver_sha256=rad['original_receiver_sha256'],comparison_sha256=rec['comparison']['output_sha256'],limitations=['Gz/Gs and directed FFT integration enclosure premises reused; no complete producer replay in this gate','historical exact-dot runtime contract remains conditional','not Lean or independent expert review'])
    save();print(r['status'],p,n,str(low),flush=True)
except Exception as exc:
    import traceback
    r.update(status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
