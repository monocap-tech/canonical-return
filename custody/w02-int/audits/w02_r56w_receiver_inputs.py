"""R5.6w: independent check of the terminal receiver's inputs: the surplus weights and the receiver coefficients.
Part A (Weil symbol): the hybrid circle symbol d_j = Re psi(1/4+i j pi/16) - log pi - (2/5) sum_n 2 kappa_n cos(j pi log n/8)
- (3/5)(399/50), kappa_n = log p/sqrt n over the 24 prime powers n<=54, t=1/2. Checks every dictionary (deficit) weight
b_j >= (t-d_j)/t, that every label of the parity below 56,000,000 with d_j<t is in the dictionary, that d_j>t beyond
(Gamma growth), and that every surplus weight satisfies d_j>t and alpha_j <= 1-t/d_j (AS / COMPARATOR-PROOF).
Part B (assembly): the receiver's Neumann, trig and pole coefficients equal the authenticated action Y times the frozen
trial coordinates, sqrt(b) E times the frozen shift, and the frozen pole shift. Float64 with exact phase reduction and
40-digit digamma below j=4096; falsification test, not an enclosure or proof.
"""
import hashlib,io,json,subprocess,sys,time,zipfile
from pathlib import Path
from fractions import Fraction as F
import numpy as np, mpmath as mp
out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True);par=sys.argv[2];assert par in('even','odd')
res={'status':'INCOMPLETE','parity':par,'scope':'terminal receiver inputs: surplus weights, deficit dictionary weights and census, receiver coefficient assembly','grade':'float64 evaluation with exact phase reduction; falsification test, not an enclosure or proof','promotion':'WITHHELD','standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(res,indent=2)+'\n')
sha=lambda b:hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def git(c,p):
    if subprocess.run(['git','cat-file','-e',c+'^{commit}'],capture_output=True).returncode:
        subprocess.run(['git','fetch','--no-tags','--depth=1','origin',c],check=True)
    return subprocess.check_output(['git','show',c+':'+p])
def ls(c,p):return subprocess.check_output(['git','ls-tree','-r','--name-only',c,p]).decode().split()
npz=lambda b:np.load(io.BytesIO(b),allow_pickle=False)
t0=time.time()
def log(*a):print(f'[{time.time()-t0:7.1f}s]',*a,flush=True)
save()
try:
    even=par=='even';pm=0 if even else 1
    tref='8ee191f8028afa6b69b89878b2eaf1269e1f21f1' if even else '6de0f57e81c694695cb05ba84b3487c795ed04c3'
    tpath='custody/w02-int/'+('r429-even-refined-terminal' if even else 'r33b-continuous')+'/'
    rdir='custody/w02-int/'+('r423-even-receiver' if even else 'r33a-receiver')+'/'
    recsha='bda3b374da5258668f4403f12729810332812c24f6275c691c4e6c1a76427e3d' if even else 'c11d51ae60751ca7825a0c2f6623f4ea6d0b1a88499de27bdb59c2c18adb41fd'
    rec=json.loads(git(tref,tpath+'result.json'));assert rec['status']=='PASS'
    rc=rec['receiver_evidence'];vb=git(rc,rdir+'receiver.npz');assert sha(vb)==recsha;v=npz(vb)
    cb=git(rc,rdir+'trial-coordinates.npz');assert sha(cb)==rec['coordinates_sha256'];co=npz(cb)
    if even:
        # BK dictionary from the authenticated T1D archive (r40 inventory), action from r421.
        ir=json.loads(git('2e3c88ad281ee08f02e5ad43641c6f4e58553543','custody/w02-int/r40-even-inventory/result.json'))
        inv={(x['stage'],x['member']):x for x in json.loads(git('2e3c88ad281ee08f02e5ad43641c6f4e58553543','custody/w02-int/r40-even-inventory/inventory.json'))}
        raw=b''.join(git(rc,n) for n in sorted(ls(rc,'custody/T1D-archives/parts/CR-INT-T1D-BK-reproducibility.zip')))
        assert len(raw)==ir['archives']['BK']['bytes'] and sha(raw)==ir['archives']['BK']['sha256'];zk=zipfile.ZipFile(io.BytesIO(raw))
        def mem(m):
            b=zk.read(m);x=inv[('BK',m)];assert len(b)==x['bytes'] and sha(b)==x['sha256'];return npz(b)
        pd=mem('even/physical_dictionary.npz');ex=mem('even/exceptional.npz')
        er=json.loads(git('3a3b96344b7f63c4996e7d31e52c193f31ee02dd','custody/w02-int/r421-even-energy/result.json'))
        ab=git('3a3b96344b7f63c4996e7d31e52c193f31ee02dd','custody/w02-int/r421-even-energy/expanded-action.npz');assert sha(ab)==er['action_sha256']
        a=npz(ab);Y=a['Y'];assert np.array_equal(a['indices'],v['ms']) and int(str(a['scale']))==10**12
        ncore=121
    else:
        dref='8170edbf61eb079a1602cc51dbb5b2ea1921d066';dd='custody/w02-int/exceptional-dictionary/'
        drec=json.loads(git(dref,dd+'result.json'))
        b1=git(dref,dd+'physical_dictionary.npz');assert sha(b1)==drec['source']['dictionary_sha256'];pd=npz(b1)
        b2=git(dref,dd+'exceptional.npz');assert sha(b2)==drec['source']['exceptional_sha256'];ex=npz(b2)
        # Odd action inventory exactly as assembled by R3.3a, authenticated by its pinned digest.
        def stage(s,pin):
            m=git(rc,f'custody/{s}/generated/sha256.txt');assert blob(m)==pin
            h={n.removeprefix('./'):x for x,n in (l.split(maxsplit=1) for l in m.decode().splitlines())}
            def load(n):
                b=git(rc,f'custody/{s}/generated/{n}');assert sha(b)==h[n];return b
            return load
        eg=stage('eg','06805c7f3bb20286f42ef00627937990cb9bf308');en=stage('en','d84732c72265bfa30f86463f8108c9e39f62880e')
        eh=json.loads(eg('extension.json'));ext=json.loads(en('extension.json'))
        head=npz(eg('odd_head_full.npz'));p=npz(en('merged/odd_combined_projection.npz'))
        def chunks(load,entries,pre,width):
            arr=[]
            for c in entries:
                lo,hi=c['lo'],c['hi'];x=npz(load(f'{pre}odd_U_{lo}_{hi}.npz'));assert np.array_equal(x['indices'],np.arange(lo,hi+1,2)) and x['Y'].shape[1]==width;arr.append(x['Y'])
            return np.vstack(arr)
        old=chunks(eg,eh['new_chunks'],'',352);new=chunks(en,ext['new_chunks'],'new/',16)
        Y=np.column_stack([head['Y'],np.vstack([p['Y'][:,119:471],old]),new]);del old,new
        kr=[]
        for lo,(ref,pin) in {1:('bdeab62ca70948e9d53e16b3cca720241fa442e6','646bfecf2d57ec57ba4c5d8b668b0cd336ad7b59'),16385:('503de659a7c1a55d9dd988006d8b93edbca41aec','7aaec2b7480f78c838b14bf66d32b1dcbcf19227'),
                             32769:('2fd0f354191214d9925057e6177caca4a144afa7','1d49d6bbab99eb47c02f07f14d6fcb4cb983ff16'),49153:('94fa653323a6750135217f943dbccb33a2b4c02e','d2f3bc09e8eff4ac152f5df50c65ec765e4246ab')}.items():
            pp=f'custody/w02-int/kernel-action/{lo}/';kb=git(ref,pp+'result.json');assert blob(kb)==pin;k=json.loads(kb)
            yb=git(ref,pp+f"odd_U_{lo}_{k['hi']}.npz");assert sha(yb)==k['action']['sha256'];kr.append(npz(yb)['Y'])
        Y=np.column_stack([Y,np.vstack(kr)]);del kr
        assert sha(np.ascontiguousarray(Y,dtype='<i8').tobytes())=='1f651dc8f79bf35dff06bd201a73143ef2cf8d8712fe66de5a007adfce40ef2f'
        assert np.array_equal(v['ms'],np.arange(1,65536,2));ncore=119
    res['inputs']={'terminal_record':tref,'receiver':rc+':'+rdir+'receiver.npz','receiver_sha256':recsha,'coordinates_sha256':rec['coordinates_sha256'],'action_shape':list(Y.shape)};save()
    log('inputs authenticated',Y.shape)
    # ---------- Part A: Weil symbol ----------
    LP=[(2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3),(11,11),(13,13),(16,2),(17,17),(19,19),(23,23),(25,5),(27,3),(29,29),(31,31),(32,2),(37,37),(41,41),(43,43),(47,47),(49,7),(53,53)]
    mp.mp.dps=40;kap=np.array([float(mp.log(q)/mp.sqrt(n)) for n,q in LP]);fk=[];fl=[]
    for n,q in LP:
        f=mp.log(n)/16;k=int(mp.floor(f*2**26));fk.append(k);fl.append(float(f-mp.mpf(k)/2**26))
    fk=np.array(fk,np.int64);fl=np.array(fl);lam=399/50;lpi=float(mp.log(mp.pi));t=0.5
    def arith(j,sgn=1):
        # 2 kappa cos(2 pi frac(j log n/16)), frac by exact 26-bit integer split.
        a=np.zeros(len(j))
        for i in range(24):a+=2*kap[i]*np.cos(2*np.pi*(((j*fk[i])%(1<<26))/2**26+j*fl[i]))
        return a
    def gam(j):
        o=np.empty(len(j));s=j<4096
        for i in np.nonzero(s)[0]:o[i]=float(mp.re(mp.digamma(mp.mpf(1)/4+1j*mp.pi*int(j[i])/16))-mp.log(mp.pi))
        z=0.25+1j*np.pi*j[~s]/16
        o[~s]=np.real(np.log(z)-1/(2*z)-1/(12*z**2)+1/(120*z**4)-1/(252*z**6)+1/(240*z**8))-lpi
        return o
    def d(j,sgn=1):j=np.asarray(j,np.int64);return gam(j)-sgn*0.4*arith(j)-0.6*lam
    # controls: asymptotic Gamma against mpmath at a few large labels
    cj=np.array([4096,10**5,7485764,55999999]);ce=max(abs(gam(np.array([x]))[0]-float(mp.re(mp.digamma(mp.mpf(1)/4+1j*mp.pi*int(x)/16))-mp.log(mp.pi))) for x in cj)
    ca=max(abs(arith(np.array([x],np.int64))[0]-float(sum(2*mp.log(q)/mp.sqrt(n)*mp.cos(mp.pi*int(x)*mp.log(n)/8) for n,q in LP))) for x in cj)
    res['symbol_controls']={'gamma_asymptotic_max_error':ce,'arith_phase_max_error':ca};save();assert ce<1e-12 and ca<1e-9
    j=pd['indices'].astype(np.int64);b=pd['weights']/int(pd['weight_scale']);assert int(pd['parity'])==pm and np.all(j%2==pm)
    assert np.array_equal(j,v['trig_indices'])
    dj=d(j);mb=b-(1-2*dj);wrong=int(np.sum(b<1-2*d(j,-1)))
    res['deficit_weights']={'labels':len(j),'min_margin_b_minus_true_deficit':float(mb.min()),'at_label':int(j[mb.argmin()]),'median_margin':float(np.median(mb)),'labels_with_d_at_least_t':int(np.sum(dj>=t)),'wrong_sign_failures':wrong};save()
    log('deficit weights',res['deficit_weights'])
    assert mb.min()>0 and wrong>100
    # census: every parity label below N with d<t is in the dictionary
    N=56_000_000;jset=np.sort(j);missing=0;closest=np.inf;cnt=0
    for s in range(pm,N,1<<23):
        jj=np.arange(s,min(s+(1<<23),N),2,dtype=np.int64);dd_=d(jj);m=dd_<t;cnt+=int(m.sum())
        if m.any():
            inn=np.isin(jj[m],jset);missing+=int((~inn).sum())
        out_=~np.isin(jj,jset);closest=min(closest,float((dd_[out_]-t).min()))
    tail=float(gam(np.array([N],np.int64))[0]-0.4*2*kap.sum()-0.6*lam)
    res['deficit_census']={'labels_scanned':len(range(pm,N,2)),'labels_with_d_below_t':cnt,'missing_from_dictionary':missing,'min_d_minus_t_outside_dictionary':closest,'tail_lower_bound_d_at_N':tail};save()
    log('census',res['deficit_census'])
    assert missing==0 and closest>0 and tail>t
    # surplus weights
    rj=v['surplus_indices'].astype(np.int64);al=v['surplus_weights']/1e8;assert np.all(rj%2==pm) and not np.intersect1d(rj,j).size
    ds=d(rj);ms_=1-t/ds-al
    res['surplus_weights']={'labels':len(rj),'min_d_minus_t':float((ds-t).min()),'min_margin_alpha':float(ms_.min()),'at_label':int(rj[ms_.argmin()]),
        'max_alpha_over_one_minus_alpha_vs_s_over_t':float((al/(1-al)/((ds-t)/t)).max())};save()
    log('surplus',res['surplus_weights'])
    assert ds.min()>t and ms_.min()>0
    # ---------- Part B: assembly ----------
    num=lambda a,s:np.array([[float(F(int(x),int(str(s)))) for x in row] for row in np.atleast_2d(a)])
    qs=int(str(co['Qscale']));xs=int(str(co['Xscale']));hs=int(str(co['shift_scale']))
    Zf=np.vstack([num(co['Q'],qs),num(co['X'],xs)]);assert Zf.shape==(Y.shape[1],v['neumann'].shape[1])
    hf=num(co['shift'],hs);n=Zf.shape[1]
    yc=num(v['neumann'],v['neumann_scale']);ref=np.zeros_like(yc)
    for s in range(0,len(Y),2048):ref[s:s+2048]=(Y[s:s+2048].astype(np.float64)/1e12)@Zf
    dy=float(np.abs(yc-ref).max()/np.abs(ref).max())
    E=ex['E'].astype(np.float64)/int(ex['scale']);assert E.shape==(len(j),ncore)
    tref_=np.sqrt(b)[:,None]*(E@hf[:ncore]);tc=num(v['trig_center'],v['trig_scale']);dt=float(np.abs(tc-tref_).max()/np.abs(tref_).max())
    pole_ok=[str(x) for x in np.atleast_2d(v['pole_coeff'])[0]]==[str(int(x)) for x in co['shift'][ncore]] and int(str(v['pole_scale']))==hs and co['shift'].shape[0]==ncore+1
    wrong_y=float(np.abs(yc-ref[:,::-1]).max()/np.abs(ref).max()) if n>1 else None
    res['assembly']={'neumann_rows':len(yc),'neumann_max_relative_diff':dy,'trig_rows':len(tc),'trig_max_relative_diff':dt,'pole_coefficients_exact':bool(pole_ok),'columns':n,'permuted_columns_neumann_diff':wrong_y};save()
    log('assembly',res['assembly'])
    assert dy<1e-12 and dt<1e-12 and pole_ok and (wrong_y is None or wrong_y>1e-3)
    res['status']='PASS_TERMINAL_RECEIVER_INPUTS_HOLD'
    res['remaining']=['semantics of the action rows Y beyond the R5.6s tiles and R5.6t tails; exceptional basis E and coordinates are choices (any trial is admissible)','directed (not float) independent enclosure; Lean']
    save();log('PASS')
except Exception as e:
    res.update(status='FAILED',error=repr(e));save();raise
