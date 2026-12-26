"""R5.6u: independent first-principles check of the terminal transport's continuous shift-action enclosures.
For the frozen terminal cell-step proposal U, z=(I+B)U with B=(6/5)(399/50 I-A), A the 48 signed prime-power
translations (kappa_n=log p/sqrt n). Computes the exact cell means of z and the exact within-cell variance Gram
from the translation semantics (fractions theta from 40-digit logarithms), and checks them against the archived
Zbar (within eZbar in operator norm) and Gz (Gz minus true Gram positive semidefinite). Float64 evaluation of
exact closed forms; falsification test, not an enclosure or proof.
"""
import hashlib,io,json,subprocess,sys
from pathlib import Path
from fractions import Fraction as F
import numpy as np, mpmath as mp
root=Path.cwd();out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True);par=sys.argv[2];assert par in('even','odd')
res={'status':'INCOMPLETE','parity':par,'scope':'terminal shift-action cell means and within-cell variance Gram vs archived Zbar and Gz','grade':'float64 evaluation of exact closed forms; falsification test, not an enclosure or proof','promotion':'WITHHELD','standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(res,indent=2)+'\n')
sha=lambda b:hashlib.sha256(b).hexdigest()
def git(c,p):
    if subprocess.run(['git','cat-file','-e',c+'^{commit}'],capture_output=True).returncode:
        subprocess.run(['git','fetch','--no-tags','--depth=1','origin',c],check=True)
    return subprocess.check_output(['git','show',c+':'+p])
save()
try:
    even=par=='even'
    # Pins as used by R4.46c (custody/w02-int/audits/w02_r446c_terminal_transport.py).
    tref='8ee191f8028afa6b69b89878b2eaf1269e1f21f1' if even else '6de0f57e81c694695cb05ba84b3487c795ed04c3'
    tpath='custody/w02-int/'+('r429-even-refined-terminal' if even else 'r33b-continuous')+'/'
    propref='7354b661dcb5786b456145780fecd1f2dfaa4685' if even else '07bf6e185d81561bea8502e33b3773519b3b8f0e'
    proppath='custody/w02-int/r427-even-refined-inverse/inverse-proposal.npz' if even else 'custody/w02-int/r33a-receiver/inverse-proposal.npz'
    rec=json.loads(git(tref,tpath+'result.json'));assert rec['status']=='PASS'
    rb=git(tref,tpath+'residual-checkpoint.npz');assert sha(rb)==rec['residual_checkpoint_sha256']
    pb=git(propref,proppath);assert sha(pb)==rec['sampled_proposal']['response_sha256']
    res['inputs']={'terminal_record':tref+':'+tpath+'result.json','residual_checkpoint_sha256':sha(rb),'proposal_sha256':sha(pb)};save()
    r_=np.load(io.BytesIO(rb),allow_pickle=False);pr=np.load(io.BytesIO(pb),allow_pickle=False)
    R=int(pr['step_scale']);assert R==int(str(r_['scale']))==10**12
    nc=int(pr['cells']);h=F(4,nc);assert h==F(str(r_['cell_width']));U=pr['step'].astype(np.float64)/R;n=U.shape[1]
    Zbar=r_['Zbar'].astype(np.float64)/R;assert Zbar.shape==U.shape
    Gz=np.array([[float(F(str(x))) for x in row] for row in r_['Gz']]);eZ=float(F(str(r_['eZbar'])))
    LP=[(2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3),(11,11),(13,13),(16,2),(17,17),(19,19),(23,23),(25,5),(27,3),(29,29),(31,31),(32,2),(37,37),(41,41),(43,43),(47,47),(49,7),(53,53)]
    mp.mp.dps=40;hf=float(h)
    def shifts(fac):
        s=[]
        for nn,q in LP:
            for sg in (1,-1):
                t=sg*mp.log(nn)/(mp.mpf(4)/nc);k=int(mp.floor(t));s.append((k,float(t-k),-fac*float(mp.log(q)/mp.sqrt(nn))))
        return s
    def get(off):
        idx=np.arange(nc)-off;o=np.zeros((nc,n));m=(idx>=0)&(idx<nc);o[m]=U[idx[m]];return o
    def evaluate(fac,lamfac):
        sh=shifts(fac);mean=(1+lamfac*399/50)*U;Dd=[]
        for k,th,wt in sh:
            a=get(k+1);b=get(k);mean=mean+wt*(th*a+(1-th)*b);Dd.append(a-b)
        return sh,mean,Dd
    sh,mean,Dd=evaluate(1.2,1.2)
    K=np.array([[w1*w2*(min(t1,t2)-t1*t2) for (_,t2,w2) in sh] for (_,t1,w1) in sh])
    Gv=np.zeros((n,n))
    for i in range(len(sh)):
        for j in range(len(sh)):Gv+=K[i,j]*(Dd[i].T@Dd[j])
    Gv*=hf
    Delta=mean-Zbar;mean_err=float(np.sqrt(max(np.linalg.eigvalsh(hf*Delta.T@Delta).max(),0)))
    mineig=float(np.linalg.eigvalsh(Gz-Gv).min());ratio=float(np.linalg.eigvalsh(Gv).max()/np.linalg.eigvalsh(Gz).max())
    _,m2,_=evaluate(1.0,1.0);wrong=float(np.sqrt(np.linalg.eigvalsh(hf*(m2-Zbar).T@(m2-Zbar)).max()))
    res['comparison']={'cells':nc,'columns':n,'shifts':len(sh),'mean_error_operator_norm':mean_err,'eZbar':eZ,
        'min_eig_Gz_minus_true':mineig,'max_eig_true_over_Gz':ratio,'Gz_max_eig':float(np.linalg.eigvalsh(Gz).max()),
        'wrong_factor_1_mean_error':wrong}
    save()
    assert mean_err<=eZ and mineig>=0 and wrong>100*eZ
    res['status']='PASS_TERMINAL_SHIFT_ACTION_MEANS_AND_GZ_HOLD'
    res['remaining']=['Gs (receiver and surplus smooth-part integration) and the PV/PS cell averages','the terminal Sylvester comparison (replayed exactly by R4.46c) and the 240-to-202 bookkeeping (R4.47)','directed (not float) independent enclosure; Lean']
    save()
except Exception as ex:
    res.update(status='FAILED',error=repr(ex));save();raise
