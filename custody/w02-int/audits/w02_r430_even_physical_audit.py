"""R4.30: frozen-coordinate source attachment replay; no new numerical solve or unconditional source admission."""
import hashlib,io,json,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p,h,git=False):
    b=p.read_bytes();assert (blob(b) if git else sha(b))==h,p;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def obj(a):return np.vectorize(int,otypes=[object])(a)
def strs(a):return np.array(a,dtype=str)
def fm(a,s):return np.vectorize(lambda x:F(int(x),int(s)),otypes=[object])(a)
def dyadic(a):
    assert np.isfinite(a).all()
    b=[float(x).as_integer_ratio() for x in a.flat];s=max(y for x,y in b)
    return np.array([x*(s//y) for x,y in b],object).reshape(a.shape),s
def sqrtup(x,g=10**40):
    assert x>=0
    q=isqrt(x.numerator*g*g//x.denominator)
    return F(q+(F(q*q,g*g)<x),g)
def rows(a):return max(sum(abs(x) for x in row) for row in a)
def opnorm(a,s):return sqrtup(F(rows(a.T@a),s*s))
def sym(a):return (a+a.T)/2
r={'status':'INCOMPLETE','scope':'exact frozen-coordinate source attachment and terminal sign replay; inherited analytic hypotheses not discharged','conditional_index':203}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
save()
try:
    md=root/'metric-evidence/custody/w02-int/r422-even-metric'
    mr=json.loads(read(md/'result.json','cba2bb6c51953c6066d85e68d8be68b7ffc2980a',True))
    assert mr['status']=='PASS_SCREEN' and mr['columns']==371 and mr['selected']['above_1e-4']==5
    assert mr['proposal_sha256']=='4f32569e88badbb332676bac420035b5125626dafa5fd6d0b5ae53b4431f2f72'
    p=npz(read(md/'joint-even-proposal.npz',mr['proposal_sha256']))
    bank=npz(read(md/'sampled-expanded-even-metric.npz',mr['gram_sha256']))
    assert p['Q'].shape==(121,121) and p['X'].shape==(128,121) and p['shift'].shape==(122,121)
    assert p['eigenvalues'][4]>0.001 and p['eigenvalues'][5]<0
    ed=root/'energy-evidence/custody/w02-int/r421-even-energy'
    er=json.loads(read(ed/'result.json','bec0d288e120d425535ef40bb8cdf82c069e8410',True))
    assert er['status']=='PASS_ATTACHMENT' and er['correctors']==128 and er['old_energy_blocks']=='LITERAL_PRESERVED'
    assert er['energy_sha256']==mr['energy_sha256'] and er['action_sha256']==mr['expanded_action_sha256']
    a=npz(read(ed/'expanded-action.npz',er['action_sha256']))
    e=npz(read(ed/'expanded-energy.npz',er['energy_sha256']))
    ms=a['indices'];Y=a['Y'];assert Y.shape==(8193,249) and Y.dtype==np.int64 and int(a['scale'])==10**12
    assert np.array_equal(ms,np.arange(0,16385,2))
    blocks=a['blocks'];assert np.array_equal(blocks,[[0,121],[121,169],[169,185],[185,201],[201,217],[217,233],[233,249]])
    allow=[F(str(v))+sqrtup(F(str(w))) for v,w in zip(a['finite_error'],a['tail_squared'])]
    assert allow==list(map(F,map(str,bank['action_allowance'])))
    inv=root/'inventory-evidence/custody/w02-int/r40-even-inventory'
    ir=json.loads(read(inv/'result.json','7f088790f9ff23bf09030307c25f8d0ab46ea29b',True));assert ir['status']=='PASS_INVENTORY'
    inventory={(v['stage'],v['member']):v for v in json.loads(read(inv/'inventory.json',ir['inventory_sha256']))}
    zs={}
    for st in ('BK','CA','BU'):
        raw=b''.join(p.read_bytes() for p in sorted((root/'custody/T1D-archives/parts'/f'CR-INT-T1D-{st}-reproducibility.zip').glob('part-*.bin')))
        assert len(raw)==ir['archives'][st]['bytes'] and sha(raw)==ir['archives'][st]['sha256']
        zs[st]=zipfile.ZipFile(io.BytesIO(raw))
    def load(st,path):
        b=zs[st].read(path);v=inventory[(st,path)];assert len(b)==v['bytes'] and sha(b)==v['sha256'];return npz(b)
    pd=load('BK','even/physical_dictionary.npz');ex=load('BK','even/exceptional.npz')
    old=load('CA','cr_int_t1d_ca/bx_full_proposal.npz');bu=load('BU','surplus_circle.npz')
    j=pd['indices'];rj=old['rj'];alpha=old['alpha']
    assert len(j)==5081 and len(set(j))==5081 and sum(j==0)==1 and np.all(j%2==0)
    assert len(rj)==1890 and len(set(rj))==1890 and np.all(rj%2==0) and np.all(rj>=0)
    assert not np.intersect1d(j,rj).size and np.all((alpha>0)&(alpha<10**8))
    assert np.array_equal(alpha,bu['alpha']) and np.array_equal(rj,bank['rj']) and np.array_equal(alpha,bank['alpha'])
    ev=root/'receiver-evidence/custody/w02-int/r423-even-receiver'
    rr=json.loads(read(ev/'result.json','cd16f71291a9a321c605ae15e5f54d9833a6b4e1',True))
    assert rr['status']=='PASS_RECEIVER'
    co=npz(read(ev/'trial-coordinates.npz','592597da454f68eab1116361f89f02a79f53c5fe2b0290fd2dff30ca583bdf1b'))
    frozen=npz(read(ev/'receiver.npz','bda3b374da5258668f4403f12729810332812c24f6275c691c4e6c1a76427e3d'))
    n=5;q,qs=obj(co['Q']),int(co['Qscale']);x,xs=obj(co['X']),int(co['Xscale']);h,hs=obj(co['shift']),int(co['shift_scale'])
    assert q.shape==(121,n) and x.shape==(128,n) and h.shape==(122,n) and min(qs,xs,hs)>0
    assert np.array_equal(q.astype(float)/qs,p['Q'][:,:n])
    assert rr['coordinates_sha256']=='592597da454f68eab1116361f89f02a79f53c5fe2b0290fd2dff30ca583bdf1b'
    assert rr['receiver_sha256']=='bda3b374da5258668f4403f12729810332812c24f6275c691c4e6c1a76427e3d'
    defect=rows(fm(q.T@q,qs*qs)-np.eye(n,dtype=object));assert defect<1
    den=qs*xs;Z=np.vstack([q*xs,x*qs]);assert Z.shape==(249,n)
    S=10**18
    yc=np.vstack([obj(Y[i:i+256])@Z*S//(den*10**12) for i in range(0,len(ms),256)])
    rounding=F(isqrt(yc.size)+1,S);assert yc.shape==(8193,n)
    G=10**50;ee=obj(ex['E']);es=int(ex['scale']);ws=int(pd['weight_scale']);ww=obj(pd['weights'])
    assert ee.shape==(5081,121) and min(ww)>0
    v=ee@h[:121];denh=es*hs;wr=np.array([isqrt(int(z)*G*G//ws) for z in ww],object)
    l=np.minimum(wr[:,None]*v,(wr[:,None]+1)*v)//denh
    u=-((-np.maximum(wr[:,None]*v,(wr[:,None]+1)*v))//denh)
    tc=(l+u)//2;tr=sqrtup(F(sum(int(z)**2 for z in np.maximum(tc-l,u-tc).flat),G*G))
    rep=tr+rounding
    mu=F(str(bank['mu']));assert mu==F(17,10000)
    delta=F(str(mr['selected']['delta']));t=F(str(mr['selected']['t']));assert delta==F(2,25) and t==F(1,8)
    # Retain selected seven weights, reserve 0.1 percent for representation.
    prior=list(map(F,('0.6596','0.1649','0.0194','0.0194','0.0776','0.0291','0.03')))
    assert sum(prior)==1 and max(abs(float(w)-v) for w,v in zip(prior,mr['selected']['weights']))<1e-14
    weights=[F(999,1000)*w for w in prior]+[F(1,1000)];assert sum(weights)==1 and min(weights)>0
    terms=[(f'action-{lo}-{hi}',v,Z[lo:hi],den) for (lo,hi),v in zip(blocks,allow)]
    terms.append(('representation',rep,np.eye(n,dtype=object),1))
    budget=np.zeros((n,n),object)
    for (_,v,m,s),weight in zip(terms,weights):budget+=v*v/weight*fm(m.T@m,s*s)
    penalty=(1+1/delta)*budget/mu
    es=int(e['scale']);A,K,D=[obj(e[k]) for k in ('A','K','D')]
    assert A.shape==(121,121) and K.shape==(128,121) and D.shape==(128,128)
    E=fm(q.T@A@q,qs*qs*es);mix=fm(x.T@K@q,xs*qs*es);E+=mix+mix.T+fm(x.T@D@x,xs*xs*es)
    ea,ek,edr=[F(str(e[k])) for k in ('A_error','K_error','D_error')]
    qn,xn=opnorm(q,qs),opnorm(x,xs);energy_radius=ea*qn**2+2*ek*qn*xn+edr*xn**2
    assert np.array_equal(E,E.T) and np.array_equal(penalty,penalty.T)
    # All exact receiver fields must agree as rational values, not ZIP bytes.
    assert np.array_equal(ms,frozen['ms']) and int(frozen['neumann_scale'])==S
    assert np.array_equal(yc,obj(frozen['neumann']))
    assert np.array_equal(j,frozen['trig_indices']) and int(frozen['trig_scale'])==G and np.array_equal(tc,obj(frozen['trig_center']))
    assert np.array_equal(h[121:],obj(frozen['pole_coeff'])) and int(frozen['pole_scale'])==hs
    assert np.array_equal(rj,frozen['surplus_indices']) and np.array_equal(alpha,frozen['surplus_weights']) and int(frozen['parity'])==0
    assert F(str(co['trig_error']))==tr and F(str(co['rounding']))==rounding
    assert list(map(F,map(str,co['weights'])))==weights
    rat=lambda z:np.vectorize(lambda a:F(str(a)),otypes=[object])(z)
    assert np.array_equal(E,rat(frozen['E'])) and np.array_equal(budget,rat(frozen['D'])) and np.array_equal(penalty,rat(frozen['penalty']))
    assert energy_radius==F(str(frozen['energy_error'])) and defect==F(rr['Q_gram_defect'])
    assert mu==F(str(frozen['mu'])) and delta==F(str(frozen['delta'])) and t==F(str(frozen['t']))
    r.update(status='PASS_RECEIVER_SOURCE_REPLAY',columns=n,action_rows=len(ms),action_columns=Z.shape[0],tn_modes=len(j),surplus_modes=len(rj),energy_radius=str(energy_radius),representation_radius=str(rep),Q_gram_defect=str(defect),source_replay={'action':'PASS','TN':'PASS','pole':'PASS','surplus':'PASS','energy':'PASS','transport':'PASS'})
    save()
    td=root/'custody/w02-int/r429-even-refined-terminal'
    term=json.loads(read(td/'result.json','10f94d4ed539e6500ccb7445e2f666f9c7225b55',True))
    assert term['status']=='PASS' and term['comparison']['exact_ldl_positive'] and term['receiver_evidence']=='8c40f199da27b62f2bf3dad62374d66b3a50df44'
    assert term['refined_evidence']=='7354b661dcb5786b456145780fecd1f2dfaa4685'
    cp=npz(read(td/'comparison.npz','423355f746f44458d583be923364a49087b4d0423909763bedb91c2c7e589847'))
    ac=npz(read(td/'assembly-checkpoint.npz','cd0506e8e60124fb09aef767605be95950b00b499aa11b5105899438a48d0272'))
    for k in ('Gu','Gz','Gs','Gr','Fup'):assert np.array_equal(cp[k],ac[k])
    d,tt=F(term['retuning']['delta']),F(term['retuning']['t']);assert d==F(1,10) and tt==F(1,4)
    H=rat(ac['Fup'])+(1+d*(1+1/tt))*rat(ac['Gr'])+d*(1+tt)*rat(ac['Gu'])
    L=E-(1+1/d)*budget/mu-H/mu-energy_radius*np.eye(n,dtype=object)
    assert np.array_equal(H,rat(cp['H'])) and np.array_equal(L,rat(cp['L']))
    lower=F(term['comparison']['lower']);assert lower==F(1853597699,5000000000000)
    B=L-lower*np.eye(n,dtype=object)
    pivots=[]
    for k in range(n):
        pivot=B[k,k];assert pivot>0;pivots.append(str(pivot))
        for i in range(k+1,n):
            for j0 in range(i,n):B[j0,i]=B[i,j0]=B[j0,i]-B[j0,k]*B[i,k]/pivot
    r.update(status='PASS_PHYSICAL_INPUT_REPLAY',terminal_lower=str(lower),exact_pivots_positive=len(pivots),terminal_reassembly='PASS',remaining=['inherited BK/BS analytic source and metric hypotheses','global rank accounting and admission review'],disposition='five-column candidate attached to authenticated physical input bank; no rank admission')
    save();print('PASS_PHYSICAL_INPUT_REPLAY',lower,flush=True)
except Exception as exc:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
