"""R5.6p: falsification test of the source normalization against the Weil explicit formula,
and semantic check of the literal AQ/AS/AW source arrays against the true Weil diagonal.
Floating-point evidence only (numpy/scipy/mpmath); no enclosure, no promotion.
"""
import hashlib,json,sys,os,zipfile,shutil,tempfile,time
from pathlib import Path
import numpy as np, mpmath as mp
from scipy.special import digamma
from numpy.polynomial.legendre import leggauss
root=Path.cwd();base=root/'custody/w02-int';parts=root/'custody/T1D-archives/parts'
out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','scope':'Weil explicit-formula normalization test of q0 and AQ/AS/AW diagonal semantics','grade':'floating-point falsification test; not an enclosure or proof','promotion':'WITHHELD','standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
TOL=1e-9
LP=[(2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3),(11,11),(13,13),(16,2),(17,17),(19,19),(23,23),(25,5),(27,3),(29,29),(31,31),(32,2),(37,37),(41,41),(43,43),(47,47),(49,7),(53,53)]
save()
try:
    # 1. Lane source: prime powers and arrays (BD reproducibility archive, sha256 pinned by R5.4d.4c1).
    lineage=json.loads((base/'r54d4c1-metric-lineage/result.json').read_text());pin=lineage['archives']['BD']['sha256']
    assert pin=='0fdff945137c129a2b6ef3d57881c56a6d87ba2ceaab45165d33c8dadb16b1e3'
    man=json.loads((base/'r434-bk-replay-preflight/result.json').read_text())['parities']
    work=Path(tempfile.mkdtemp());zp=work/'BD.zip'
    with zp.open('wb') as f:
        for q in sorted((parts/'CR-INT-T1D-BD-reproducibility.zip').glob('part-*.bin')):f.write(q.read_bytes())
    assert sha(zp.read_bytes())==pin
    with zipfile.ZipFile(zp) as z:
        for i in z.infolist():
            if '/' not in i.filename:(work/i.filename).write_bytes(z.read(i))
    arrays={}
    for name in ('aq_deficits.npz','as_surplus.npz','aw_low_bounds.npz'):
        b=(work/name).read_bytes()
        for par in ('even','odd'):assert sha(b)==man[par]['manifest'][name]['sha256'],(name,par)
        arrays[name]=np.load(work/name,allow_pickle=False)
    cwd=os.getcwd();os.chdir(work);sys.path.insert(0,str(work))
    import am_prime
    os.chdir(cwd)
    assert sorted(am_prime.pp.items())==LP,'prime-power list differs from n<=54'
    r['lane_prime_powers']='24 prime powers n<=e^4 with kappa_n=log(p)/sqrt(n), equal to am_prime.pp';save()
    # 2. Explicit formula three-way test.
    mp.mp.dps=25;R=700.0;t0=time.time();zs=[];n=1
    while True:
        g=float(mp.zetazero(n).imag)
        if g>R:break
        zs.append(g);n+=1
    zs=np.array(zs);r['zeros']={'count':len(zs),'height':R,'seconds':round(time.time()-t0,1),'source':'mpmath 1.3.0 zetazero, imaginary parts'};save()
    X,Wt=leggauss(1600);xi,w=leggauss(12000);xi=(xi+1)*R/2;w=w*R/2
    gam_xi=np.real(digamma(0.25+0.5j*xi))
    r['explicit_formula']={}
    for par,sig in (('even',1),('odd',-1)):
        for half in (2.0,1.7):
            Xh,Wh=X*half,Wt*half
            def bump(y):
                y=np.asarray(y,float);m=np.abs(y)<half;o=np.zeros_like(y);o[m]=np.exp(-1/(1-(y[m]/half)**2));return o
            def pieces(y):
                p=bump(y);return (p,p*y**2) if par=='even' else (p*y,p*y**3)
            v=(lambda y:np.cosh(y/2)) if par=='even' else (lambda y:np.sinh(y/2))
            a0,e0=pieces(Xh);c=-np.sum(Wh*a0*v(Xh))/np.sum(Wh*e0*v(Xh));nr=np.sqrt(np.sum(Wh*(a0+c*e0)**2))
            def f(y,c=c,nr=nr):
                a,b=pieces(y);return (a+c*b)/nr
            Fv=f(Xh);trig=np.cos if par=='even' else np.sin
            fh=lambda rr:trig(np.outer(np.atleast_1d(rr),Xh))@(Wh*Fv)
            h=fh(xi)**2
            def line(shift=0.25,logc=np.log(np.pi),pk=1.0):
                gm=gam_xi if shift==0.25 else np.real(digamma(shift+0.5j*xi))
                arch=2*np.sum(w*gm*h)/(2*np.pi)-logc*np.sum(Wh*Fv*Fv)
                prime=sum(np.log(p)/np.sqrt(n)*2*np.sum(Wh*Fv*f(Xh+np.log(n))) for n,p in LP)
                return float(arch-pk*prime)
            ql=line();qz=float(2*np.sum(fh(zs)**2))
            J=np.arange(0 if par=='even' else 1,int(R*8/np.pi)+2,2);om=J*np.pi/8
            cj=fh(om)/2.0
            if par=='even':cj[0]=np.sum(Wh*Fv)/np.sqrt(8)
            mj=np.real(digamma(0.25+0.5j*om))-np.log(np.pi)
            aj=2*(np.cos(np.outer(om,[np.log(n) for n,_ in LP]))@[np.log(p)/np.sqrt(n) for n,p in LP])
            img=sum(2*np.exp(-8*(2*l+.5))/(1-sig*np.exp(-8*(2*l+.5)))*np.sum(Wh*Fv*(np.cosh if par=='even' else np.sinh)((2*l+.5)*Xh))**2 for l in range(8))
            qc=float(np.sum((mj-aj)*cj**2)+img)
            wrong={'primes_halved':line(pk=0.5)-qz,'log_2pi':line(logc=np.log(2*np.pi))-qz,'psi_shift_1/2':line(shift=0.5)-qz}
            rec={'support_half_width':half,'pole_moment':float(np.sum(Wh*Fv*v(Xh))),'fhat_at_height':float(fh(R)[0]),
                 'q0_line':ql,'q0_circle_plus_image':qc,'q0_zero_sum':qz,'image_term':float(img),
                 'line_minus_zeros':ql-qz,'circle_minus_zeros':qc-qz,'wrong_normalization_minus_zeros':wrong}
            r['explicit_formula'][f'{par}_{half}']=rec;save()
            assert abs(rec['pole_moment'])<1e-12 and abs(rec['fhat_at_height'])<1e-12
            assert abs(ql-qz)<TOL and abs(qc-qz)<TOL,(par,half)
            assert all(abs(x)>1e-4 for x in wrong.values())
            if half==2.0:assert img>100*TOL,'image term not discriminated'
    # 3. Diagonal semantics of the literal source arrays.
    kap=np.array([np.log(p)/np.sqrt(n) for n,p in LP]);ln=np.array([np.log(n) for n,_ in LP])
    lam=399/50;t=0.5;N=56_000_000;W=10**8
    def dtrue(j):
        om=np.asarray(j)*np.pi/8;a=2*(np.cos(np.outer(om,ln))@kap)
        return np.real(digamma(0.25+0.5j*om))-np.log(np.pi)-0.4*a-0.6*lam
    aw=arrays['aw_low_bounds.npz']['d'];assert aw.shape==(1024,)
    gap=dtrue(np.arange(1024))-aw/1e8
    sem={'aw_low_gap':[float(gap.min()),float(gap.max())]}
    assert 0<=gap.min() and gap.max()<0.05
    aq,as_=arrays['aq_deficits.npz'],arrays['as_surplus.npz']
    for par in (0,1):
        jd=aq[f'j{par}'];b=aq[f'b{par}']/W;js=as_[f'j{par}'];al=as_[f'a{par}']/W
        assert np.all(jd%2==par) and np.all(js%2==par) and np.all(jd>=1024) and np.all(js>=1024)
        g1=dtrue(jd)-t*(1-b);g2=dtrue(js)-t/(1-al)
        listed=np.zeros(N,bool);listed[jd]=True;listed[js]=True;mn=np.inf;cnt=0
        for s in range(1024+par,N,4_000_000):
            j=np.arange(s,min(N,s+4_000_000),2,dtype=np.int64);j=j[~listed[j]];cnt+=len(j);mn=min(mn,float(dtrue(j).min()))
        tail=float(dtrue(np.arange(N+par,4*N,2000,dtype=np.int64)).min())
        sem[('even','odd')[par]]={'deficits':len(jd),'deficit_gap':[float(g1.min()),float(g1.max())],'surpluses':len(js),
            'surplus_gap':[float(g2.min()),float(g2.max())],'unlisted_checked':cnt,'unlisted_min_d':mn,'sampled_min_d_above_N':tail}
        assert 0<=g1.min() and g1.max()<0.05 and 0<=g2.min() and g2.max()<0.05 and mn>t and tail>t
        r['diagonal_semantics']=sem;save()
    r['status']='PASS_SOURCE_NORMALIZATION_MATCHES_WEIL_EXPLICIT_FORMULA'
    r['remaining']=['proof-grade (not floating) statement of the explicit-formula identification','outer lift/action chain (BO lifts, normalization, correctors, transport) attachment','later exceptional-sector reduction to 202 and Lean']
    save()
except Exception as e:
    r.update(status='FAILED',error=repr(e));save();raise
