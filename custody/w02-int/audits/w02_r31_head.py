"""R3.1 recover literal BO signed head energy and attach to R3.0.
All certified bounds are rational; eigensolve is a proposal only.
"""
import hashlib,io,json,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
bo,direct,screen,out=map(Path,sys.argv[1:]);out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p,h,git=False):
    b=p.read_bytes();assert (blob(b) if git else sha(b))==h,p;return b
def load(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def obj(a):return np.vectorize(int,otypes=[object])(a)
def fm(a,s):return np.vectorize(lambda x:F(int(x),s),otypes=[object])(a)
def norm(a,s):
    q=sum(int(x)**2 for x in a.flat);t=isqrt(q)
    return F(t+(t*t<q),s)
def up(x,s=10**70):return F(-((-x.numerator*s)//x.denominator),s)
def dyadic(a):
    b=[float(x).as_integer_ratio() for x in a.flat];s=max(y for x,y in b)
    return np.array([x*(s//y) for x,y in b],object).reshape(a.shape),s
def rownorm(a):return max(sum(abs(x) for x in row) for row in a)
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def strs(a):return np.array(a,dtype=str)
r={'status':'INCOMPLETE','scope':'finite head attachment and finite upper witness screen only; conditional source identities; no Schur lower sign'}
save()
try:
    dr=json.loads(read(direct/'result.json','a532b10186e270f9fab142bc2e83bdf704bd9971',True))
    sr=json.loads(read(screen/'result.json','2dbac121c788b7d680c69bfc75d4d3d7005c5bf6',True))
    assert dr['status']=='PASS' and sr['status']=='PASS_SCREEN' and not sr['negative_upper_candidates']
    de=load(read(direct/'direct-energy.npz',dr['output_sha256']))
    assert dr['output_sha256']==sr['source_sha256']=='b67bfaa2533321a3b39add941f3652f1ba11e150ed4b5a7848b7cb7a96d2da6d'
    pr=load(read(screen/'joint-proposal.npz',sr['proposal_sha256']))
    old=load(read(screen/'finite-energy-bracket.npz',sr['bracket_sha256']))
    parts=sorted(bo.glob('part-*.bin'));assert len(parts)==22
    b=b''.join(x.read_bytes() for x in parts)
    assert sha(b)=='de9ed042d12afda71513b8110d0cf10cab84451e20aa4e7546d9dde2dfb54fb4'
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        assert z.testzip() is None
        def get(n):
            a=[x for x in z.namelist() if Path(x).name==n];assert len(a)==1,n;return z.read(a[0])
        manifest=get('bo_sha256.txt').decode()
        def auth(n):
            v=get(n);m=[l.split(maxsplit=1)[0] for l in manifest.splitlines() if len(l.split(maxsplit=1))==2 and Path(l.split(maxsplit=1)[1].lstrip('*')).name==n]
            assert len(m)==1 and sha(v)==m[0],n
            return v
        wb=auth('odd_normalization.npz');jb=auth('odd_joint.npz');pb=auth('bn_energy.py')
    assert sha(wb)==dr['direct']['bo_normalization_sha256']=='e85263de1ccc4ae6d6e3dc8cbcea03850e628c23bbc2070e412b4a7eaf8e6953'
    assert sha(pb)=='11f2e6aadec7f1997366b50a081bd49e80a4f368b478c41bbec740d629190efa'
    w=load(wb);j=load(jb);ids=list(map(int,j['indices']))
    assert len(ids)==len(set(ids))==139 and all(n>1 and n%2 for n in ids)
    assert set(ids)<=set(map(int,de['indices']))
    C=obj(w['coefficient']);cs=int(w['coefficient_scale']);S=10**80
    assert C.shape==(139,119) and cs>0
    W=C*S//cs;ew=F(str(w['coefficient_error']))+F(C.size,S)
    assert ew==F(dr['direct']['coefficient_errors']['head'])
    # Identical BO lift coefficient ordering as direct-energy source.
    (out/'bn_energy.py').write_bytes(pb);sys.path.insert(0,str(out.resolve()))
    from bn_energy import build,D
    a,_=build([1]+ids,1)
    lo=np.array([[x.l for x in row] for row in a],object);hi=np.array([[x.h for x in row] for row in a],object)
    assert np.array_equal(lo,lo.T) and np.array_equal(hi,hi.T)
    M=(lo+hi)//2;rad=np.maximum(M-lo,hi-M)
    em=norm(rad,D);nm=norm(M,D);nw=norm(W,S)
    A=W.T@M@W;sa=S*S*D
    ea=up(nm*(2*nw*ew+ew*ew)+em*(nw+ew)**2)
    assert np.array_equal(A,A.T)
    dev=rownorm(fm(A,sa)-np.eye(119,dtype=object))
    # Old BO envelope is in the same coordinates. Row-norm check is sufficient
    # but not necessary; if it fails do not silently inherit a contradiction.
    eps=F(22,10**6)
    assert dev+ea<=eps,('BO envelope not reproduced by row bound',float(dev+ea))
    np.savez_compressed(out/'head-energy.npz',A=strs(A),scale=str(sa),error=str(ea),
        indices=np.array(ids),coefficient=strs(W),coefficient_scale=str(S),coefficient_error=str(ew),
        signed_lo=strs(lo),signed_hi=strs(hi),signed_scale=str(D))
    r.update(status='HEAD_ATTACHED',head=119,support=139,head_radius=str(ea),
        identity_deviation_row_bound=str(dev+ea),previous_head_allowance=str(eps),
        head_sha256=sha((out/'head-energy.npz').read_bytes()),
        bo_normalization_sha256=sha(wb),bo_joint_sha256=sha(jb),primitive_sha256=sha(pb))
    save();print('PASS full head attachment; radius',float(ea),'identity deviation',float(dev+ea),flush=True)
    # Attach to exact same mixed and corrector blocks and frozen full-head X.
    names=['K','D','kernel_K','kernel_Dcross','kernel_Dnew']
    scales=[int(de[k+'_scale']) for k in names];assert len(set(scales))==1
    s=scales[0];m={k:obj(de[k]) for k in names};e={k:F(str(de[k+'_error'])) for k in names}
    K=np.vstack([m['K'],m['kernel_K']])
    B=np.block([[m['D'],m['kernel_Dcross'].T],[m['kernel_Dcross'],m['kernel_Dnew']]])
    assert K.shape==(384,119) and B.shape==(384,384) and np.array_equal(B,B.T)
    ek=e['K']+e['kernel_K'];eb=e['D']+2*e['kernel_Dcross']+e['kernel_Dnew']
    X,xs=dyadic(pr['X']);assert X.shape==(384,119)
    cross=fm(X.T@K,xs*s);corr=fm(X.T@B@X,xs*xs*s)
    E=fm(A,sa)+cross+cross.T+corr
    nx=norm(X,xs);er=ea+2*nx*ek+nx*nx*eb
    assert np.array_equal(E,E.T)
    np.savez_compressed(out/'joint-finite-energy.npz',center=strs(E),radius=str(er),X=strs(X),Xscale=str(xs))
    # Frozen R3.0 exact eight-column pair, with actual head replacing I.
    q,qs=obj(old['q']),int(old['qs']);x,ts=obj(old['x']),int(old['xs'])
    assert q.shape==(119,8) and x.shape==(384,8)
    def bracket(q,qs,x,ts):
        G=fm(q.T@A@q,qs*qs*sa)
        H=fm(x.T@K@q,ts*s*qs)
        T=fm(x.T@B@x,ts*ts*s)
        center=G+H+H.T+T
        nq=norm(q,qs);nx=norm(x,ts);err=ea*nq*nq+2*nx*nq*ek+nx*nx*eb
        eye=np.eye(q.shape[1],dtype=object)
        return center,center-err*eye,center+err*eye,err
    e0,l0,u0,r0=bracket(q,qs,x,ts)
    oldcenter=np.vectorize(lambda z:F(str(z)),otypes=[object])(old['center'])
    assert np.array_equal(e0-oldcenter,fm(q.T@A@q,qs*qs*sa)-fm(q.T@q,qs*qs))
    # New candidate directions from the actual attached center; numerical only.
    ff=np.vectorize(float,otypes=[float])(E);val,V=np.linalg.eigh((ff+ff.T)/2)
    q1,q1s=dyadic(V[:,:16]);x1,x1s=dyadic(pr['X']@V[:,:16])
    e1,l1,u1,r1=bracket(q1,q1s,x1,x1s)
    neg0=[i for i in range(8) if u0[i,i]<0];neg1=[i for i in range(16) if u1[i,i]<0]
    np.savez_compressed(out/'trial-brackets.npz',q0=strs(q),q0scale=str(qs),x0=strs(x),x0scale=str(ts),
        lower0=strs(l0),upper0=strs(u0),q1=strs(q1),q1scale=str(q1s),x1=strs(x1),x1scale=str(x1s),
        lower1=strs(l1),upper1=strs(u1),radius0=str(r0),radius1=str(r1))
    r.update(status='PASS_ATTACHMENT',joint_radius=str(er),frozen_eight_radius=str(r0),new_sixteen_radius=str(r1),
        frozen_eight_upper=[str(u0[i,i]) for i in range(8)],new_sixteen_upper=[str(u1[i,i]) for i in range(16)],
        frozen_negative_candidates=neg0,new_negative_candidates=neg1,
        numerical_spectrum=[float(v) for v in val],
        joint_sha256=sha((out/'joint-finite-energy.npz').read_bytes()),
        trials_sha256=sha((out/'trial-brackets.npz').read_bytes()),
        disposition='STOP for independent source witness revalidation' if neg0 or neg1 else 'no negative upper diagonal witness in tested directions; finite upper matrix only')
    save();print('PASS matched full finite energy attachment',float(er),'negative candidates',neg0,neg1,flush=True)
except Exception as ex:
    r.update(status='FAILED',error=repr(ex));save();raise
