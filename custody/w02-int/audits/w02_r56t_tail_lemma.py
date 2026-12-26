"""R5.6t: test the BO/BQ structured tail lemma against the actual signed action beyond the head cutoff.
For rows m past the cutoff, run the pinned bq_action.py row evaluator (validated against the Weil line form by
R5.6s), apply the archived corrector coefficients exactly, and compare the Euclidean norm of each action row with
the lemma's pointwise bound sum_l (36 m_l W^2l/x^(2l+1) + 2 h_l W^(2l+1)/x^(2l+2)) + 74 W^2r A/x^(2r+1), x=w_m,
recomputed here at 120 digits from bq_tail.py's definitions. High-precision falsification test; not an enclosure.
"""
import sys,os,io,zipfile,tempfile,time,json,hashlib
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np, mpmath as mp
root=Path.cwd();parts=root/'custody/T1D-archives/parts'
out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True);par=sys.argv[2];p=int(par=='odd');starts=[int(x) for x in sys.argv[3].split(',')]
mp.mp.dps=120;W=4096;r_order=16
res={'status':'INCOMPLETE','parity':par,'scope':'structured tail lemma bound vs actual normalized action rows beyond the cutoff','grade':'high-precision floating falsification test; not an enclosure or proof','promotion':'WITHHELD','standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(res,indent=2)+'\n')
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
save()
try:
    tsv=(root/'custody/ce/evidence/archive-sha256.tsv').read_bytes();assert blob(tsv)=='27a8cc6465de311f8ae5eeb8a25e68000d77a748'
    pins={l.split('\t')[0]:l.split('\t')[2] for l in tsv.decode().splitlines()[1:] if l.strip()}
    stage='BQ' if p else 'BU';name=f'CR-INT-T1D-{stage}-reproducibility.zip'
    raw=b''.join(q.read_bytes() for q in sorted((parts/name).glob('part-*.bin')));assert sha(raw)==pins[name]
    z=zipfile.ZipFile(io.BytesIO(raw));work=Path(tempfile.mkdtemp());bq=work/'cr_int_t1d_bq';bq.mkdir()
    for n in ('bn_energy.py','bq_action.py','bq_tail.py'):(bq/n).write_bytes(z.read(n))
    cb=z.read(f'{par}_corrector.npz');(bq/f'{par}_corrector.npz').write_bytes(cb)
    res['sources']={'archive':name,'bq_action_sha256':sha(z.read('bq_action.py')),'bq_tail_sha256':sha(z.read('bq_tail.py')),'corrector_sha256':sha(cb)};save()
    src=(bq/'bq_action.py').read_text()
    a1="Y=(R@B*S+X@TB)*YS//(S*S*BS)";a2="Y=np.concatenate(Ytiles);assert len(Y)==len(ms);err=sum(tile_err,F(0));assert err<F(1,10**5)"
    assert src.count(a1)==1 and src.count(a2)==1
    src=src.replace(a1,"CAPTURE.append((list(tile),[[(v.l+v.h)//2 for v in row] for row in rows],[[(v.l+v.h)//2 for v in row] for row in left]));"+a1).replace(a2,"raise SystemExit")
    cwd=os.getcwd();os.chdir(bq);sys.path.insert(0,str(bq));cap=[]
    for lo in starts:
        sys.argv=['bq_action.py',str(p),str(lo+14),str(lo)];g={'__file__':str(bq/'bq_action.py'),'__name__':'__main__','CAPTURE':cap}
        try:exec(compile(src,'bq_action.py','exec'),g)
        except SystemExit:pass
    os.chdir(cwd)
    Dg=g['D'];TRi=[[(v.l+v.h)//2 for v in row] for row in g['tr']];ns=g['ns']
    c=np.load(io.BytesIO(cb),allow_pickle=False);C=[[int(x) for x in row] for row in c['coefficient']];CS=int(c['coefficient_scale']);ec=mp.mpf(F(str(c['coefficient_error'])).numerator)/F(str(c['coefficient_error'])).denominator
    nlift=len(C);ncol=len(C[0]);assert nlift==len(ns)-1
    Cm=mp.matrix([[mp.mpf(x)/CS for x in row] for row in C])
    nc=mp.sqrt(sum(Cm[i,j]**2 for i in range(nlift) for j in range(ncol)))
    # lemma scalars (independent mpmath evaluation of bq_tail definitions)
    PI=mp.pi;w=[PI*n/4 for n in ns];rr=[(mp.mpf(1)/4+w[0]**2)/(mp.mpf(1)/4+x*x) for x in w[1:]]
    LP=[(2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3),(11,11),(13,13),(16,2),(17,17),(19,19),(23,23),(25,5),(27,3),(29,29),(31,31),(32,2),(37,37),(41,41),(43,43),(47,47),(49,7),(53,53)]
    d=[x*mp.im(mp.digamma(mp.mpf(1)/4+1j*x/2))/2+sum(mp.log(q)/mp.sqrt(k)*x*mp.sin(x*mp.log(k)) for k,q in LP) for x in w]
    A=(isqrt(nlift)+1+mp.sqrt(sum(t*t for t in rr))+1)*(nc+ec)
    aks=[mp.mpf(4*k+1)/2 for k in range(1,60)];E=[mp.exp(-4*a) for a in aks]
    def rownorm(v):
        u=[x-t*v[0] for x,t in zip(v[1:],rr)];row=[sum(u[i]*Cm[i,j] for i in range(nlift)) for j in range(ncol)]
        return mp.sqrt(sum(x*x for x in row))+mp.sqrt(sum(x*x for x in u))*ec
    def lrow(l):
        m=[(x/W)**(2*l) for x in w];h=[a*b/W for a,b in zip(d,m)]
        for ak,ev in zip(aks,E):
            t=(-1)**(p+l)*ev*(ak/W)**(2*l)/W;h=[x+t*(ak*ak)/(ak*ak+y*y) for x,y in zip(h,w)]
        return m,h
    con=[rownorm(v) for l in (0,1) for v in lrow(l)]
    ms=[];hs=[]
    for l in range(2,r_order):
        m,h=lrow(l);ms.append(rownorm(m));hs.append(rownorm(h))
    res['lemma']={'A':mp.nstr(A,12),'constraint_rows_M0_H0_M1_H1':[mp.nstr(x,6) for x in con],'M2':mp.nstr(ms[0],8),'H2':mp.nstr(hs[0],8)};save()
    rows=[]
    for tile,Rr,Xr in cap:
        for m,Rrow,Xrow in zip(tile,Rr,Xr):
            ent=[mp.mpf(Rrow[i])/Dg+sum(mp.mpf(Xrow[k])*TRi[k][i] for k in range(len(Xrow)))/Dg/Dg for i in range(nlift)]
            act=[sum(ent[i]*Cm[i,j] for i in range(nlift)) for j in range(ncol)];true=mp.sqrt(sum(a*a for a in act))
            x=PI*m/4;assert x>=2*W
            head=sum(36*mm*mp.mpf(W)**(2*l)/x**(2*l+1)+2*hh*mp.mpf(W)**(2*l+1)/x**(2*l+2) for l,mm,hh in zip(range(2,r_order),ms,hs))
            rem=74*mp.mpf(W)**(2*r_order)*A/x**(2*r_order+1);bound=head+rem
            # crude unstructured action size for comparison: raw lift entries without the moment cancellation
            raw=mp.sqrt(sum(e*e for e in ent))*nc
            rows.append({'m':m,'action_row_norm':mp.nstr(true,8),'lemma_bound':mp.nstr(bound,8),'ratio':float(true/bound),'raw_entry_scale':mp.nstr(raw,6)})
            res['rows']=rows;save()
    worst=max(x['ratio'] for x in rows)
    res['summary']={'rows_tested':len(rows),'max_ratio_action_over_bound':worst,'all_within_bound':worst<=1,'constraints_small':all(float(x)<1e-20 for x in con)}
    save()
    assert worst<=1
    res['status']='PASS_TAIL_LEMMA_BOUNDS_ACTUAL_ACTION_ROWS'
    res['remaining']=['rows between tested points; directed enclosure of the action rows beyond the cutoff','the squared-tail integration N B_N^2/18 itself','terminal transport (R4.46c); exceptional-sector reduction 240 to 202 and Lean']
    save()
except Exception as ex:
    res.update(status='FAILED',error=repr(ex));save();raise
