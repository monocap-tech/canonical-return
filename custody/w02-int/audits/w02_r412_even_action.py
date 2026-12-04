"""R4.12 third-batch disjoint even action shard with independent direct entry checks."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import hashlib,json,io,os,sys,subprocess,shutil
import numpy as np
root=Path.cwd();lo,hi=map(int,(os.environ['LO'],os.environ['HI']))
out=root/'custody/w02-int/r412-even-action'/str(lo);out.mkdir(parents=True,exist_ok=True)
ev=root/'corrector-evidence/custody/w02-int/r4112-even-corrector'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p,h):
    b=p.read_bytes();assert sha(b)==h,p;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def obj(a):return np.vectorize(int,otypes=[object])(a)
def norm(a,s):
    q=sum(int(v)**2 for v in a.flat);r=isqrt(q);return F(r+(r*r<q),s)
r={'status':'INCOMPLETE','lo':lo,'hi':hi,'source_commit':os.environ['GITHUB_SHA'],'scope':'conditional directed new even action only; no rank admission'}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
save()
try:
    raw=(ev/'result.json').read_bytes();assert blob(raw)=='c91bcf7dd0fa11087b76e9e8e140d764d71bac53'
    rec=json.loads(raw);assert rec['status']=='PASS_CORRECTOR' and rec['scored_candidates']==1835 and rec['new_inverse_solves']==0
    b=read(ev/'even_corrector.npz','8087b638355c04b5256f20d247cda76a3cc09d18caf9899680f2de1896340f58')
    c=npz(b);assert c['coefficient'].shape==(157,16) and list(map(int,c['new']))==rec['new']
    audit=json.loads(read(ev/'receiver-audit.json','ec1da0da6ae29633eec5b29e50d3ed314b544327f157950d8f57946b259ac1f8'))
    assert audit['columns']==16 and audit['rank_receiver']==125 and audit['new_indices']==rec['new']
    err=F(str(c['coefficient_error']));assert err==F(audit['coefficient_error'])
    assert err+F(c['coefficient'].size,10**65)<=F(audit['action_input_allowance'])==F(1,10**45)
    tail=read(ev/'even_U_tail.npz','b2418cebb79048de652376317c2c05001e4c8dc7f7c8767f00cf6dca0aa62485')
    t=npz(tail);ix=list(map(int,t['cutoff'])).index(16384);tau=F(str(t['tail'][ix]));assert tau>=0
    r.update(status='INPUT_PASS',corrector_sha256=sha(b),tail_sha256=sha(tail),tail_squared_upper=str(tau),tail_at_65536=str(F(str(t['tail'][list(map(int,t['cutoff'])).index(65536)]))))
    save()
    work=Path(os.environ['RUNNER_TEMP'])/'r412-even';work.mkdir()
    (work/'even_corrector.npz').write_bytes(b)
    (work/'bn_energy.py').write_bytes(read(ev/'bn_energy.py','11f2e6aadec7f1997366b50a081bd49e80a4f368b478c41bbec740d629190efa'))
    source=root/'custody/ee/generated/sources/cr_int_t1d_ca/bq_action.py'
    (work/'bq_action.py').write_bytes(read(source,'8d5442f03fb67a51f968925110d64ffa365b9a56ba2b3136e2be9467a2705d75'))
    # Producer checkpoints retained even on a subprocess failure.
    try:
        subprocess.run([sys.executable,str(work/'bq_action.py'),'0',str(hi),str(lo)],cwd=work,check=True)
    finally:
        for f in work.glob('even_U_*.npz'):shutil.copyfile(f,out/f.name)
    dst=out/f'even_U_{lo}_{hi}.npz';y=npz(dst.read_bytes());ids=np.arange(lo,hi+1,2)
    assert np.array_equal(y['indices'],ids) and y['Y'].shape==(len(ids),16) and y['Y'].dtype==np.int64
    YS=int(y['scale']);ey=F(str(y['error']))
    assert YS==10**12 and ey==sum(map(F,map(str,y['tile_errors'])),F(0))
    assert ey>=F(y['Y'].size,YS)
    r.update(status='ACTION_ATTACHED',rows=len(ids),columns=16,finite_action_error=str(ey),action_sha256=sha(dst.read_bytes()));save()
    # Direct original signed divided differences plus individual exp terms,
    # independent of producer's phase recurrence and factored contraction.
    sys.path.insert(0,str(work))
    from bn_energy import I,D,pi,psi,logi,sqrtint,trig,e2
    ns=[0]+list(map(int,c['indices']));assert len(set(ns))==len(ns)
    U=obj(c['coefficient']);S=int(c['coefficient_scale'])
    test=sorted(set([lo,hi,int(ids[len(ids)//2])]+[m for m in rec['new'] if lo<=m<=hi]))
    alln=sorted(set(ns+test));w={n:psi(n)[0] for n in alln}
    pp={}
    for p in range(2,55):
        if all(p%i for i in range(2,isqrt(p)+1)):
            a=p
            while a<=54:pp[a]=p;a*=p
    assert len(pp)==24
    wt=[(logi(I(p))/sqrtint(a),logi(I(a))) for a,p in pp.items()]
    bd={n:psi(n)[2]/(2*w[n])+psi(n)[3]/4 if n else psi(n)[3]/2 for n in alln}
    mG={n:psi(n)[1]-logi(pi) for n in alln}
    d={n:w[n]*psi(n)[2]/2+w[n]*sum((a*trig(w[n]*s,1) for a,s in wt),I(0)) for n in alln}
    ad={n:sum((a*(2*(4-s) if not n else (4-s)*trig(w[n]*s,0)-trig(w[n]*s,1)/w[n]) for a,s in wt),I(0)) for n in alln}
    def raw(m,n):
        if m==n:return bd[m]-ad[m]+(4 if not m else 2)*mG[m]
        return 2*(d[m]-d[n])/(w[m]**2-w[n]**2)
    rr=[(F(1,4)+w[0]**2)/(F(1,4)+w[n]**2) for n in ns[1:]]
    ex=[(F(4*k+1,2),-2*F(4*k+1,2)**2*e2**(4*k+1)) for k in range(1,40)]
    tr=[[1/(ak*ak+w[n]**2)-v/(ak*ak+w[0]**2) for n,v in zip(ns[1:],rr)] for ak,_ in ex]
    tailerr=(4*e2**161/(1-e2**4)).h;T=10**75
    for m in test:
        vals=[raw(m,n)-v*raw(m,0) for n,v in zip(ns[1:],rr)]
        for (ak,a),row in zip(ex,tr):
            x=a/(ak*ak+w[m]**2);vals=[v+x*z for v,z in zip(vals,row)]
        vals=[v.widen(tailerr)/(I(2) if m==0 else sqrtint(2)) for v in vals]
        l=np.array([v.l*T//D for v in vals],object);h=np.array([-((-v.h*T)//D) for v in vals],object);R=(l+h)//2
        er=norm(np.maximum(R-l,h-R),T);yy=R@U
        eta=norm(R,T)*err+er*(norm(U,S)+err)
        k=(m-lo)//2
        assert norm(yy*YS-obj(y['Y'][k])*T*S,T*S*YS)<=eta+ey,m
    r.update(status='PASS_SHARD',independent_test_rows=test,independent_entry_overlaps=16*len(test))
    save();print('PASS_SHARD',lo,hi,len(ids),'direct entry overlaps',16*len(test),flush=True)
except Exception as e:
    import traceback
    r.update(last_completed_status=r['status'],status='FAILED',error=repr(e),traceback=traceback.format_exc());save();raise
