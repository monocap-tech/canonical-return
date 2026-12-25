"""R5.6q: BN signed Neumann energy (the matrix the BO lifts normalize) against the Weil line form of R5.6p.
Floating-point falsification test: every archived BN energy entry must match q0 computed independently on the line
(Plancherel Re psi(1/4+ir/2)-log pi integral minus the 24 translation pairings). No enclosure, no promotion.
"""
import hashlib,io,json,sys,zipfile,time
from pathlib import Path
import numpy as np
from scipy.special import digamma
from numpy.polynomial.legendre import leggauss
root=Path.cwd();base=root/'custody/w02-int';parts=root/'custody/T1D-archives/parts'
out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True);par=sys.argv[2];assert par in('even','odd');p=int(par=='odd')
R=2e5;TOL=1e-7
r={'status':'INCOMPLETE','parity':par,'scope':'BN complete signed Neumann energy on the pole-null extension lifts vs the Weil line form','grade':'floating-point falsification test; not an enclosure or proof','promotion':'WITHHELD','standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
sha=lambda b:hashlib.sha256(b).hexdigest()
LP=[(2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3),(11,11),(13,13),(16,2),(17,17),(19,19),(23,23),(25,5),(27,3),(29,29),(31,31),(32,2),(37,37),(41,41),(43,43),(47,47),(49,7),(53,53)]
save()
try:
    audit=json.loads((base/'r54d2-archive-audit/result.json').read_text())
    apin=audit['archives']['BN']['sha256'];assert apin=='bbacffd4300d895415b7506d69bd51cbc8437e6017b2851e2f62879ee35b3d5a'
    epin={x['name']:x['sha256'] for x in audit['upstream_manifests']['BN/cr_int_t1d_bn/bn_sha256.txt']['same_archive']}
    raw=b''.join(q.read_bytes() for q in sorted((parts/'CR-INT-T1D-BN-reproducibility.zip').glob('part-*.bin')));assert sha(raw)==apin
    z=zipfile.ZipFile(io.BytesIO(raw));name=f'{par}_extension_energy.npz';eb=z.read('cr_int_t1d_bn/'+name);assert sha(eb)==epin[name]
    src=z.read('cr_int_t1d_bn/bn_energy.py');assert sha(src)==epin['bn_energy.py']
    f=np.load(io.BytesIO(eb),allow_pickle=False);Dsc=int(str(f['scale']));idx=f['indices'].astype(np.int64);nm=len(idx)
    lo=[[int(a) for a in row] for row in f['lo']];hi=[[int(a) for a in row] for row in f['hi']]
    cen=np.array([[(a+b)/2/Dsc for a,b in zip(x,y)] for x,y in zip(lo,hi)]);wid=max(b-a for x,y in zip(lo,hi) for a,b in zip(x,y))/Dsc
    assert cen.shape==(nm,nm) and np.all(idx%2==p) and len(set(idx.tolist()))==nm and p not in idx.tolist()
    r['inputs']={'archive_sha256':apin,'energy_sha256':sha(eb),'bn_energy_py_sha256':sha(src),'lifts':nm,'max_index':int(idx.max()),'archived_max_interval_width':wid};save()
    ns=np.r_[p,idx];w=ns*np.pi/4;rr=(0.25+w[0]**2)/(0.25+w[1:]**2)
    X,Wt=leggauss(16000);X=2*X;Wt=2*Wt
    e=lambda n,x:np.cos(n*np.pi/4*(x+2))
    V=np.array([e(n,X)-c*e(p,X) for n,c in zip(idx,rr)])
    pm=float(np.abs(V@(Wt*np.exp(X/2))).max());r['pole_moment_max']=pm;assert pm<1e-10
    def Ef(d):
        d=np.asarray(d,float);o=np.empty(d.shape,complex);s=np.abs(d)<1e-7;o[~s]=(np.exp(4j*d[~s])-1)/(1j*d[~s]);o[s]=4+8j*d[s];return o
    def fh(rv):
        one=lambda wn:0.5*(Ef(rv+wn)+Ef(rv-wn));ph=np.exp(-2j*rv);b0=one(w[0])
        return np.array([ph*(one(wn)-c*b0) for wn,c in zip(w[1:],rr)])
    t=time.monotonic();arch=np.zeros((nm,nm));edges=np.arange(0,R+1e-9,0.25);xg,wg=leggauss(10)
    for c in range(0,len(edges)-1,4000):
        b=edges[c+1:c+4001][:,None];a=edges[c:c+4000][:len(b)][:,None]
        rv=((xg[None,:]+1)*(b-a)/2+a).ravel();wv=(wg[None,:]*(b-a)/2).ravel()
        m=np.real(digamma(0.25+0.5j*rv))-np.log(np.pi);Fm=fh(rv);arch+=np.real((Fm*(wv*m))@Fm.conj().T)/np.pi
    ci=1-rr;tailc=2/np.pi*(np.log(R/(2*np.pi))+1)/R;arch+=np.outer(ci,ci)*tailc
    gram=V@(Wt[:,None]*V.T)
    prime=np.zeros((nm,nm))
    for n,pr in LP:
        s=np.log(n);Y=(X+2)*(4-s)/4-2;Wy=Wt*(4-s)/4
        A1=np.array([e(k,Y+s)-c*e(p,Y+s) for k,c in zip(idx,rr)]);B1=np.array([e(k,Y)-c*e(p,Y) for k,c in zip(idx,rr)])
        M=A1@(Wy[:,None]*B1.T);prime+=np.log(pr)/np.sqrt(n)*(M+M.T)
    q=arch-prime;d=q-cen;r['seconds']=round(time.monotonic()-t,1)
    wrong={'log_2pi':float(np.abs(d-np.log(2)*gram).max()),'primes_halved':float(np.abs(d+prime/2).max())}
    r['comparison']={'entries':nm*nm,'max_abs_difference':float(np.abs(d).max()),'median_abs_difference':float(np.median(np.abs(d))),
        'max_abs_archived':float(np.abs(cen).max()),'tolerance':TOL,'tail_coefficient':tailc,'wrong_normalization_max_difference':wrong}
    save()
    assert np.abs(d).max()<TOL and all(v>1e-3 for v in wrong.values())
    r['status']='PASS_BN_SIGNED_ENERGY_MATCHES_WEIL_LINE_FORM'
    r['remaining']=['BO joint lifts, energy normalization congruence and coefficient allowances (R4.38-R4.40 receipts) beyond this energy identity','correctors, finite action, tails and terminal transport attachment','exceptional-sector reduction 240 to 202 and Lean']
    save()
except Exception as ex:
    r.update(status='FAILED',error=repr(ex));save();raise
