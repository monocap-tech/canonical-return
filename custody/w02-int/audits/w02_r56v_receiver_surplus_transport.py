"""R5.6v: independent first-principles check of the terminal transport's receiver and surplus enclosures.
Rebuilds, from the frozen receiver coefficients and the frozen cell-step U, the represented receiver V (Neumann
cosines cos(n pi(x+2)/4)/sqrt2 with constant 1/2, parity-circle modes cos or sin(j pi x/8)/2 with even constant
1/sqrt8, pole cosh(x/2) even or sinh(x/2) odd) and the surplus action S u = sum_j alpha_j/(1-alpha_j) <psi_j,u>_I psi_j
(COMPARATOR-PROOF: R D0^-1 R* with D0=diag(1-alpha)). Exact cell averages are summed directly (midpoint phase from an
exact integer angle reduction, times sinc), not by FFT. Checks the archived surplus coefficients SC, the cell averages
PV and PS (pointwise and within ePV, ePS in operator norm), and that Gs dominates the exact within-cell variance Gram of
s=V-S and (h/3)^2 times the exact derivative Gram of s on I (closed-form integrals). Float64 evaluation of exact closed
forms; falsification test, not an enclosure or proof.
"""
import hashlib,io,json,subprocess,sys,time
from pathlib import Path
from fractions import Fraction as F
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True);par=sys.argv[2];assert par in('even','odd')
res={'status':'INCOMPLETE','parity':par,'scope':'terminal receiver and surplus cell averages PV, PS, coefficients SC and smooth variance Gs','grade':'float64 evaluation of exact closed forms; falsification test, not an enclosure or proof','promotion':'WITHHELD','standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(res,indent=2)+'\n')
sha=lambda b:hashlib.sha256(b).hexdigest()
def git(c,p):
    if subprocess.run(['git','cat-file','-e',c+'^{commit}'],capture_output=True).returncode:
        subprocess.run(['git','fetch','--no-tags','--depth=1','origin',c],check=True)
    return subprocess.check_output(['git','show',c+':'+p])
t0=time.time()
def log(*a):print(f'[{time.time()-t0:7.1f}s]',*a,flush=True)
save()
try:
    even=par=='even'
    # Pins as used by R4.46c and R5.6u.
    tref='8ee191f8028afa6b69b89878b2eaf1269e1f21f1' if even else '6de0f57e81c694695cb05ba84b3487c795ed04c3'
    tpath='custody/w02-int/'+('r429-even-refined-terminal' if even else 'r33b-continuous')+'/'
    propref='7354b661dcb5786b456145780fecd1f2dfaa4685' if even else '07bf6e185d81561bea8502e33b3773519b3b8f0e'
    proppath='custody/w02-int/r427-even-refined-inverse/inverse-proposal.npz' if even else 'custody/w02-int/r33a-receiver/inverse-proposal.npz'
    recpath='custody/w02-int/'+('r423-even-receiver' if even else 'r33a-receiver')+'/receiver.npz'
    recsha='bda3b374da5258668f4403f12729810332812c24f6275c691c4e6c1a76427e3d' if even else 'c11d51ae60751ca7825a0c2f6623f4ea6d0b1a88499de27bdb59c2c18adb41fd'
    rec=json.loads(git(tref,tpath+'result.json'));assert rec['status']=='PASS'
    rb=git(tref,tpath+'residual-checkpoint.npz');assert sha(rb)==rec['residual_checkpoint_sha256']
    pb=git(propref,proppath);assert sha(pb)==rec['sampled_proposal']['response_sha256']
    vb=git(rec['receiver_evidence'],recpath);assert sha(vb)==recsha
    av={}
    for k in('PV','PS','SC'):
        b=git(tref,tpath+f'averages-{k}.npz');assert sha(b)==rec['averages_checkpoint']['files'][f'averages-{k}.npz'];av[k]=np.load(io.BytesIO(b),allow_pickle=False)
    res['inputs']={'terminal_record':tref+':'+tpath+'result.json','receiver':rec['receiver_evidence']+':'+recpath,'receiver_sha256':recsha,'proposal_sha256':sha(pb),'residual_checkpoint_sha256':sha(rb),'averages_sha256':rec['averages_checkpoint']['files']};save()
    r_=np.load(io.BytesIO(rb),allow_pickle=False);pr=np.load(io.BytesIO(pb),allow_pickle=False);v=np.load(io.BytesIO(vb),allow_pickle=False)
    R=int(pr['step_scale']);assert R==int(str(r_['scale']))==10**12==int(str(av['PV']['scale']))==int(str(av['PS']['scale']))
    nc=int(pr['cells']);h=F(4,nc);assert h==F(str(r_['cell_width']));hf=float(h)
    U=pr['step'].astype(np.float64)/R;n=U.shape[1];assert U.shape[0]==nc;assert (int(v['parity'])==0) if even else ('parity' not in v.files)
    PVa=av['PV']['values'].astype(np.float64)/R;PSa=av['PS']['values'].astype(np.float64)/R
    SCs=int(str(av['SC']['scale']));SCa=np.array([[int(x)/SCs for x in row] for row in av['SC']['values']])
    ePV=float(F(rec['averages_checkpoint']['ePV']));ePS=float(F(rec['averages_checkpoint']['ePS']))
    assert F(str(r_['ePV']))==F(rec['averages_checkpoint']['ePV']) and F(str(r_['ePS']))==F(rec['averages_checkpoint']['ePS'])
    Gs=np.array([[float(F(str(x))) for x in row] for row in r_['Gs']])
    num=lambda a,s:np.array([[int(x) for x in row] for row in np.atleast_2d(a)],dtype=np.float64)/int(str(s))
    # Basis: amp*cos(J*pi*x/8+Q*pi/2) on I=[-2,2).
    ms=v['ms'].astype(np.int64);ti=v['trig_indices'].astype(np.int64);rj=v['surplus_indices'].astype(np.int64)
    Jn=np.where(ms==0,0,2*ms);Qn=ms%4;An=np.where(ms==0,0.5,1/np.sqrt(2))
    Jt=ti;Qt=np.zeros_like(ti) if even else np.full_like(ti,3);At=np.where(ti==0,1/np.sqrt(8),0.5)
    Js=rj;Qs=np.zeros_like(rj) if even else np.full_like(rj,3);As=np.full(len(rj),0.5);assert np.all(rj>0)
    pm=0 if even else 1;assert np.all(ms%2==pm) and np.all(ti%2==pm) and np.all(rj%2==pm)
    Cn=num(v['neumann'],v['neumann_scale']);Ct=num(v['trig_center'],v['trig_scale']);pc=num(v['pole_coeff'],v['pole_scale'])[0]
    alpha=v['surplus_weights'].astype(np.float64)/1e8;assert np.all((alpha>0)&(alpha<1))
    res['basis']={'neumann':len(ms),'trig':len(ti),'surplus':len(rj),'cells':nc,'columns':n,'max_label':int(max(Jn.max(),Jt.max(),Js.max()))};save()
    M=16*nc;ctab=np.cos(2*np.pi*np.arange(M)/M);base=4*np.arange(nc,dtype=np.int64)+2-2*nc
    def sincJ(J):
        t=J*np.pi/(4*nc);return np.where(J==0,1.0,np.sin(t)/np.where(J==0,1,t))
    def cellcos(J,Q):
        # cos at cell midpoints: angle 2*pi*K/M, K=J(4i+2-2nc)+4nc*Q mod M exact in int64.
        return ctab[(np.outer(base,J)+4*nc*Q[None,:])%M]
    def averages(J,Q,A,C,B=96):
        o=np.zeros((nc,C.shape[1]));w=A*sincJ(J)
        for s in range(0,len(J),B):
            sl=slice(s,s+B);o+=cellcos(J[sl],Q[sl])@(w[sl,None]*C[sl])
        return o
    def project(J,Q,A,B=96):
        # <amp cos(J pi x/8+Q pi/2), u>_I = h*sum_i U_i * cell average.
        o=np.zeros((len(J),n));w=A*sincJ(J)
        for s in range(0,len(J),B):
            sl=slice(s,s+B);o[sl]=hf*w[sl,None]*(cellcos(J[sl],Q[sl]).T@U)
        return o
    log('projecting U on surplus modes')
    proj=project(Js,Qs,As);cs=(alpha/(1-alpha))[:,None]*proj
    dsc=np.abs(cs-SCa).max();scmax=np.abs(SCa).max()
    wrong_sc=np.abs(alpha[:,None]*proj-SCa).max()
    res['surplus_coefficients']={'max_abs_diff':float(dsc),'max_abs':float(scmax),'relative':float(dsc/scmax),'coefficient_error_claimed':float(F(rec['averages_checkpoint']['coefficient_error'])),'wrong_weight_alpha_diff':float(wrong_sc)};save()
    log('surplus coefficients',res['surplus_coefficients'])
    assert dsc<=1e-11*scmax and wrong_sc>1e3*dsc
    log('surplus cell averages')
    PS=averages(Js,Qs,As,cs)
    xm=-2+(np.arange(nc)+0.5)*hf
    gavg=(4/hf)*np.sinh(hf/4)*(np.cosh(xm/2) if even else np.sinh(xm/2))
    gwrong=(4/hf)*np.sinh(hf/4)*(np.sinh(xm/2) if even else np.cosh(xm/2))
    log('receiver cell averages')
    PV=averages(np.r_[Jn,Jt],np.r_[Qn,Qt],np.r_[An,At],np.vstack([Cn,Ct]))
    trig=PV.copy();PV=trig+gavg[:,None]*pc[None,:];PVw=trig+gwrong[:,None]*pc[None,:]
    opn=lambda D:float(np.sqrt(max(np.linalg.eigvalsh(hf*D.T@D).max(),0)))
    sqn=np.sqrt(4*n)
    def cmp(name,mine,arch,e,wrong=None):
        D=mine-arch;d={'operator_norm_error':opn(D),'claimed':e,'pointwise_max':float(np.abs(D).max()),'pointwise_claimed':e/sqn,
            'floor_window_in_grid_units':[float((D*R).min()),float((D*R).max())]}
        if wrong is not None:d['wrong_model_operator_norm_error']=opn(wrong-arch)
        res[name]=d;save();log(name,d);return d
    dS=cmp('PS',PS,PSa,ePS,averages(Js,Qs,As,alpha[:,None]*proj))
    dV=cmp('PV',PV,PVa,ePV,PVw)
    # Float slack 1e-13 on the pointwise test; archived values are floors on the 1e-12 grid.
    for d in(dS,dV):
        assert d['operator_norm_error']<=d['claimed'] and d['pointwise_max']<=d['pointwise_claimed']+1e-13
        assert d['wrong_model_operator_norm_error']>100*d['claimed']
    # Smooth part s=V-S as amp*cos(...) plus pole; closed-form Gram on I.
    J=np.r_[Jn,Jt,Js];Q=np.r_[Qn,Qt,Qs];A=np.r_[An,At,As];C=np.vstack([Cn,Ct,-cs])
    c4=np.array([1.,0,-1,0]);s8=np.array([0,np.sqrt(.5),1,np.sqrt(.5),0,-np.sqrt(.5),-1,-np.sqrt(.5)]);co8=np.roll(s8,-2)
    def Icos(K,Qq):
        Kf=K.astype(np.float64);return c4[Qq%4]*np.where(K==0,4.0,16*s8[K%8]/(np.pi*np.where(K==0,1,Kf)))
    def gram_trig(J,Q,A,C,B=256):
        G=np.zeros((n,n))
        for s in range(0,len(J),B):
            sl=slice(s,s+B);Jb=J[sl,None];Qb=Q[sl,None]
            Mb=0.5*(Icos(np.abs(Jb-J[None,:]),np.where(Jb>=J[None,:],Qb-Q[None,:],Q[None,:]-Qb))+Icos(Jb+J[None,:],Qb+Q[None,:]))
            Mb*=A[sl,None]*A[None,:];G+=C[sl].T@(Mb@C)
        return G
    def exp_cos(a,J,Q):
        # int_I e^{a x} cos(J pi x/8+Q pi/2) dx, exact angle tables.
        w=J*np.pi/8;e2=co8[J%8]+1j*s8[J%8];z=a+1j*w;ph=np.array([1,1j,-1,-1j])[Q%4]
        return np.real(ph*(np.exp(2*a)*e2-np.exp(-2*a)/e2)/z)
    def gram_with_pole(J,Q,A,C,cp,ce):
        # Pole p(x)=ce[0] e^{x/2}+ce[1] e^{-x/2} times row vector cp.
        G=gram_trig(J,Q,A,C)
        v=(A*(ce[0]*exp_cos(0.5,J,Q)+ce[1]*exp_cos(-0.5,J,Q)))@C
        pp=(ce[0]**2+ce[1]**2)*(np.exp(2)-np.exp(-2))+8*ce[0]*ce[1]
        return G+np.outer(v,cp)+np.outer(cp,v)+pp*np.outer(cp,cp)
    sg=1.0 if even else -1.0
    log('Gram of s on I')
    Gss=gram_with_pole(J,Q,A,C,pc,(0.5,0.5*sg))
    avg=PV-PS;Gvar=Gss-hf*avg.T@avg
    log('derivative Gram of s on I')
    Gder=gram_with_pole(J,Q+1,A*J*np.pi/8,C,pc,(0.25,-0.25*sg))
    e1=lambda M:float(np.linalg.eigvalsh((M+M.T)/2).min())
    sc=float(np.linalg.eigvalsh(Gs).max())
    res['smooth_variance']={'Gs_max_eig':sc,'true_variance_max_eig':float(np.linalg.eigvalsh(Gvar).max()),'true_variance_min_eig':e1(Gvar),
        'min_eig_Gs_minus_true_variance':e1(Gs-Gvar),'min_eig_Gs_minus_h3sq_derivative':e1(Gs-(hf/3)**2*Gder),
        'min_eig_poincare_hpi_derivative_minus_variance':e1((hf/np.pi)**2*Gder-Gvar),'max_eig_true_over_Gs':float(np.linalg.eigvalsh(Gvar).max()/sc),
        'derivative_gram_max_eig':float(np.linalg.eigvalsh(Gder).max()),'s_gram_max_eig':float(np.linalg.eigvalsh(Gss).max())}
    save();log(res['smooth_variance'])
    sv=res['smooth_variance']
    assert sv['true_variance_min_eig']>-1e-10*sc and sv['min_eig_Gs_minus_true_variance']>=0 and sv['min_eig_Gs_minus_h3sq_derivative']>=0
    assert sv['min_eig_poincare_hpi_derivative_minus_variance']>=-1e-10*sc
    res['status']='PASS_TERMINAL_RECEIVER_SURPLUS_AVERAGES_AND_GS_HOLD'
    res['remaining']=['surplus weights alpha (AS producer) and receiver coefficients taken as given inputs','the terminal Sylvester comparison (replayed exactly by R4.46c) and the 240-to-202 bookkeeping (R4.47)','directed (not float) independent enclosure; Lean']
    save();log('PASS')
except Exception as ex:
    res.update(status='FAILED',error=repr(ex));save();raise
