"""R5.6r: independent 140-digit mpmath evaluation of BN's complete signed Neumann energy formula on the pole-null
extension lifts, checked entry by entry against the archived 10^-110 directed intervals that BO's lifts and energy
congruence consume. Independent implementation (mpmath digamma, trigamma, log, trig, exp), not bn_energy.py.
Not a directed enclosure; a falsification test at the precision BO's normalizer needs.
"""
import hashlib,io,json,sys,zipfile,time
from pathlib import Path
import numpy as np, mpmath as mp
root=Path.cwd();base=root/'custody/w02-int';parts=root/'custody/T1D-archives/parts'
out_dir=Path(sys.argv[1]).resolve();out_dir.mkdir(parents=True,exist_ok=True);par=sys.argv[2];assert par in('even','odd');p=int(par=='odd')
mp.mp.dps=140
res={'status':'INCOMPLETE','parity':par,'scope':'BN signed Neumann energy intervals vs independent 140-digit evaluation','grade':'high-precision floating falsification test; not a directed enclosure or proof','promotion':'WITHHELD','standing_conditional_index':202}
def save():(out_dir/'result.json').write_text(json.dumps(res,indent=2)+'\n')
sha=lambda b:hashlib.sha256(b).hexdigest()
save()
try:
    audit=json.loads((base/'r54d2-archive-audit/result.json').read_text())
    apin=audit['archives']['BN']['sha256'];assert apin=='bbacffd4300d895415b7506d69bd51cbc8437e6017b2851e2f62879ee35b3d5a'
    epin={x['name']:x['sha256'] for x in audit['upstream_manifests']['BN/cr_int_t1d_bn/bn_sha256.txt']['same_archive']}
    raw=b''.join(q.read_bytes() for q in sorted((parts/'CR-INT-T1D-BN-reproducibility.zip').glob('part-*.bin')));assert sha(raw)==apin
    z=zipfile.ZipFile(io.BytesIO(raw));name=f'{par}_extension_energy.npz';eb=z.read('cr_int_t1d_bn/'+name);assert sha(eb)==epin[name]
    f=np.load(io.BytesIO(eb),allow_pickle=False)
    D=int(str(f['scale']));idx=[int(x) for x in f['indices']];ns=[p]+idx;N=len(ns)
    lo=[[int(a) for a in row] for row in f['lo']];hi=[[int(a) for a in row] for row in f['hi']]
    t=time.time();PI=mp.pi
    w=[PI*n/4 for n in ns];w2=[x*x for x in w];m=[];S=[];Bd=[];J=[]
    for n,x in zip(ns,w):
        zz=mp.mpf(1)/4+1j*x/2;ps=mp.digamma(zz);c=mp.re(mp.psi(1,zz))
        s=mp.im(ps)/(2*x) if n else c/4
        m.append(mp.re(ps)-mp.log(PI));S.append(s);Bd.append(s+c/4 if n else 2*s);J.append(x*x*s)
    LP=[(2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3),(11,11),(13,13),(16,2),(17,17),(19,19),(23,23),(25,5),(27,3),(29,29),(31,31),(32,2),(37,37),(41,41),(43,43),(47,47),(49,7),(53,53)]
    A=[[mp.mpf(0)]*N for _ in range(N)]
    for n,pr in LP:
        s=mp.log(n);wt=mp.log(pr)/mp.sqrt(n);sn=[mp.sin(x*s) for x in w];cs=[mp.cos(x*s) for x in w]
        for i in range(N):
            for j in range(i+1):
                if i==j:v=2*(4-s) if ns[i]==0 else (4-s)*cs[i]-sn[i]/w[i]
                else:v=(sn[j]-sn[i])/(w[i]-w[j])-(sn[i]+sn[j])/(w[i]+w[j])
                A[i][j]+=wt*v
    mass=[4 if n==0 else 2 for n in ns]
    G=[[None]*N for _ in range(N)]
    for i in range(N):
        for j in range(i+1):
            v=Bd[i] if i==j else 2*(J[i]-J[j])/(w2[i]-w2[j]);G[i][j]=G[j][i]=v-A[i][j]+(mass[i]*m[i] if i==j else 0)
    r=[(mp.mpf(1)/4+w2[0])/(mp.mpf(1)/4+x) for x in w2[1:]];M=N-1
    out=[[G[i+1][j+1]-r[i]*G[0][j+1]-r[j]*G[i+1][0]+r[i]*r[j]*G[0][0] for j in range(M)] for i in range(M)]
    for k in range(1,90):
        a=2*k+mp.mpf(1)/2;tt=[1/(a*a+w2[i+1])-r[i]/(a*a+w2[0]) for i in range(M)];c=(-1)**(p+1)*2*a*a*mp.exp(-4*a)
        for i in range(M):
            for j in range(i+1):out[i][j]+=c*tt[i]*tt[j]
    def check(vals):
        inside=0;mn=None
        for i in range(M):
            for j in range(i+1):
                v=vals[i][j]*D;l,h=lo[i][j],hi[i][j]
                if l<=v<=h:
                    inside+=1;fr=float(min(v-l,h-v)/(h-l));mn=fr if mn is None else min(mn,fr)
        return inside,mn
    total=M*(M+1)//2;inside,mn=check(out)
    noexp=[[G[i+1][j+1]-r[i]*G[0][j+1]-r[j]*G[i+1][0]+r[i]*r[j]*G[0][0] for j in range(M)] for i in range(M)]
    # log 2pi variant: m shifts by -log 2 on every Neumann mode; energy shifts by -log2 * <v_i,v_j>
    l2=mp.log(2);g=[[(mass[0]*r[i]*r[j])+(2 if i==j else 0) for j in range(M)] for i in range(M)]
    wrong=[[out[i][j]-l2*g[i][j] for j in range(M)] for i in range(M)]
    a1,_=check(noexp);a2,_=check(wrong)
    width=max(h-l for x,y in zip(lo,hi) for l,h in zip(x,y))
    res['comparison']={'lifts':M,'entries_checked':total,'inside':inside,'min_margin_fraction':mn,'archived_max_width':str(mp.mpf(width)/D),
        'dps':mp.mp.dps,'exp_terms':89,'without_exponential_terms_inside':a1,'log_2pi_inside':a2,'seconds':round(time.time()-t,1)}
    save()
    assert inside==total and a1<total//10 and a2<total//10
    res['status']='PASS_BN_ENERGY_INTERVALS_CONTAIN_INDEPENDENT_HIGH_PRECISION_VALUES'
    res['remaining']=['directed (not floating) independent enclosure; proof of the AF Neumann identity (tested at 1e-8 by R5.6q)','BO congruence normalization already replayed literally by R4.39/R4.40 on these intervals; corrector, action, tail and transport links','exceptional-sector reduction 240 to 202 and Lean']
    save()
except Exception as ex:
    res.update(status='FAILED',error=repr(ex));save();raise
