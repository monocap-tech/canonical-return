"""R5.6s: the BQ signed rectangular action evaluator (source of the corrector, receiver and head rows) against the
Weil line form of R5.6p. Runs the pinned bq_action.py on one 256-row tile, captures its interval rows R and
exponential factors X, T before the corrector coefficients are applied, and compares every entry of R+XT with
q0(e_m/sqrt(mass_m), v_i) computed on the line. Floating-point falsification test; no enclosure, no promotion.
"""
import sys,os,io,zipfile,tempfile,time,json,hashlib
from pathlib import Path
import numpy as np
from scipy.special import digamma
from numpy.polynomial.legendre import leggauss
root=Path.cwd();base=root/'custody/w02-int';parts=root/'custody/T1D-archives/parts'
out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True);par=sys.argv[2];p=int(par=='odd');lo_m=int(sys.argv[3]);RC=float(sys.argv[4])
TOL=1e-7
res={'status':'INCOMPLETE','parity':par,'tile_start':lo_m,'scope':'BQ rectangular signed action rows vs the Weil line form','grade':'floating-point falsification test; not an enclosure or proof','promotion':'WITHHELD','standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(res,indent=2)+'\n')
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
save()
try:
    tsv=(root/'custody/ce/evidence/archive-sha256.tsv').read_bytes();assert blob(tsv)=='27a8cc6465de311f8ae5eeb8a25e68000d77a748'
    pins={l.split('\t')[0]:l.split('\t')[2] for l in tsv.decode().splitlines()[1:] if l.strip()}
    stage='BQ' if p else 'BU';name=f'CR-INT-T1D-{stage}-reproducibility.zip'
    raw=b''.join(q.read_bytes() for q in sorted((parts/name).glob('part-*.bin')));assert sha(raw)==pins[name]
    z=zipfile.ZipFile(io.BytesIO(raw))
    work=Path(tempfile.mkdtemp());bqdir=work/'cr_int_t1d_bq';bqdir.mkdir()
    for n in ('bn_energy.py','bq_action.py'):(bqdir/n).write_bytes(z.read(n))
    (bqdir/f'{par}_corrector.npz').write_bytes(z.read(f'{par}_corrector.npz'))
    res['sources']={'archive':name,'archive_sha256':pins[name],'bq_action_sha256':sha(z.read('bq_action.py')),'bn_energy_sha256':sha(z.read('bn_energy.py')),'corrector_sha256':sha(z.read(f'{par}_corrector.npz'))};save()
    src=(bqdir/'bq_action.py').read_text()
    a1="Y=(R@B*S+X@TB)*YS//(S*S*BS)";a2="Y=np.concatenate(Ytiles);assert len(Y)==len(ms);err=sum(tile_err,F(0));assert err<F(1,10**5)"
    assert src.count(a1)==1 and src.count(a2)==1
    src=src.replace(a1,"CAPTURE.append((list(tile),[[(v.l+v.h)/2/D for v in row] for row in rows],[[(v.l+v.h)/2/D for v in row] for row in left]));"+a1).replace(a2,"raise SystemExit")
    cap=[];cwd=os.getcwd();os.chdir(bqdir);sys.path.insert(0,str(bqdir))
    sys.argv=['bq_action.py',str(p),str(lo_m+510),str(lo_m)]
    g={'__file__':str(bqdir/'bq_action.py'),'__name__':'__main__','CAPTURE':cap}
    try:exec(compile(src,'bq_action.py','exec'),g)
    except SystemExit:pass
    os.chdir(cwd)
    TR=np.array([[(v.l+v.h)/2/g['D'] for v in row] for row in g['tr']])
    ns=g['ns'];rr=np.array([(x.l+x.h)/2/g['D'] for x in g['rr']])
    assert len(cap)==1;ms=np.array(cap[0][0]);act=np.array(cap[0][1])+np.array(cap[0][2])@TR;idx=np.array(ns[1:])
    # line form
    X,Wt=leggauss(16000);X=2*X;Wt=2*Wt
    e=lambda n,x:np.cos(n*np.pi/4*(x+2))
    mass=lambda n:4.0 if n==0 else 2.0
    wl=idx*np.pi/4;w0=p*np.pi/4;wm=ms*np.pi/4
    def Ef(d):
        d=np.asarray(d,float);o=np.empty(d.shape,complex);s=np.abs(d)<1e-7;o[~s]=(np.exp(4j*d[~s])-1)/(1j*d[~s]);o[s]=4+8j*d[s];return o
    def fv(rv):
        one=lambda wn:0.5*(Ef(rv+wn)+Ef(rv-wn));ph=np.exp(-2j*rv);b0=one(w0)
        return np.array([ph*(one(wn)-c*b0) for wn,c in zip(wl,rr)])
    def fm(rv):
        ph=np.exp(-2j*rv);return np.array([ph*0.5*(Ef(rv+wn)+Ef(rv-wn))/np.sqrt(mass(n)) for wn,n in zip(wm,ms)])
    t=time.time();arch=np.zeros((len(ms),len(idx)));edges=np.arange(0,RC+1e-9,0.25);xg,wg=leggauss(10)
    for c in range(0,len(edges)-1,2000):
        b=edges[c+1:c+2001][:,None];a=edges[c:c+2000][:len(b)][:,None]
        rv=((xg[None,:]+1)*(b-a)/2+a).ravel();wv=(wg[None,:]*(b-a)/2).ravel()
        mm=np.real(digamma(0.25+0.5j*rv))-np.log(np.pi)
        arch+=np.real((fm(rv)*(wv*mm))@fv(rv).conj().T)/np.pi
    # tail: fhat_m ~ e^{-2ir}((-1)^m e^{4ir}-1)/(ir)/sqrt(mass); v_i ~ (1-r_i)(...)
    arch+=np.outer(1/np.sqrt([mass(n) for n in ms]),1-rr)*2/np.pi*(np.log(RC/(2*np.pi))+1)/RC
    LP=[(2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3),(11,11),(13,13),(16,2),(17,17),(19,19),(23,23),(25,5),(27,3),(29,29),(31,31),(32,2),(37,37),(41,41),(43,43),(47,47),(49,7),(53,53)]
    prime=np.zeros_like(arch)
    for n,pr in LP:
        s=np.log(n);Y=(X+2)*(4-s)/4-2;Wy=Wt*(4-s)/4
        Em=lambda x:np.array([e(k,x)/np.sqrt(mass(k)) for k in ms]);Vl=lambda x:np.array([e(k,x)-c*e(p,x) for k,c in zip(idx,rr)])
        prime+=np.log(pr)/np.sqrt(n)*(Em(Y+s)@(Wy[:,None]*Vl(Y).T)+Em(Y)@(Wy[:,None]*Vl(Y+s).T))
    q=arch-prime;d=q-act
    G=Em_all=np.array([e(k,X)/np.sqrt(mass(k)) for k in ms])@(Wt[:,None]*np.array([e(k,X)-c*e(p,X) for k,c in zip(idx,rr)]).T)
    wrong={'log_2pi':float(np.abs(d+np.log(2)*G).max()),'primes_halved':float(np.abs(d+prime/2).max())}
    res['comparison']={'rows':len(ms),'m_first':int(ms[0]),'m_last':int(ms[-1]),'lifts':len(idx),'entries':int(d.size),'R':RC,
        'max_abs_difference':float(np.abs(d).max()),'median_abs_difference':float(np.median(np.abs(d))),'max_abs_entry':float(np.abs(act).max()),
        'tolerance':TOL,'wrong_normalization_max_difference':wrong,'seconds':round(time.time()-t,1)}
    save()
    # The log 2pi shift moves q0 by -log2 <e_m/sqrt(mass_m), v_i>; on tiles where no row index meets a lift index
    # that Gram block is zero, so the test is only informative where the block is nonzero.
    gmax=float(np.abs(G).max());res['comparison']['gram_block_max']=gmax
    checks=['primes_halved']+(['log_2pi'] if gmax>1e-3 else []);res['comparison']['discrimination_checks']=checks;save()
    assert np.abs(d).max()<TOL and all(wrong[k]>1e-3 for k in checks)
    res['status']='PASS_BQ_SIGNED_ACTION_ROWS_MATCH_WEIL_LINE_FORM'
    res['remaining']=['corrector coefficient solves and right-inverse residuals (replayed exactly by R4.41-R4.43) on these rows','rows outside the tested tiles; directed (not floating) independent enclosure','finite action, tails, terminal transport; exceptional-sector reduction 240 to 202 and Lean']
    save()
except Exception as ex:
    res.update(status='FAILED',error=repr(ex));save();raise
