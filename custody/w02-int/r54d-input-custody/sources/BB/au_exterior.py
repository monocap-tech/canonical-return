#!/usr/bin/env python3
"""AS: finite positive-surplus whitening via inverse-compression inequality.
Requires AQ derived arrays and AS certified surplus arrays. AR's exact binary64
integer-dot arithmetic model is retained. No eigenproposal trusted.
"""
from pathlib import Path
exec(Path('ar_signed.py').read_text().split('counts=[]')[0])
a=np.load('as_surplus.npz')
S=2**25

def cross_interval(j,w,k,alpha,p):
    roots=lambda b:np.array([isqrt(int(x)*R*R//W) for x in b],dtype=np.int64)
    r=roots(w); rr=roots(alpha)
    assert all(int(y)**2*W<=int(x)*R*R<(int(y)+1)**2*W for x,y in zip(w,r))
    assert all(int(y)**2*W<=int(x)*R*R<(int(y)+1)**2*W for x,y in zip(alpha,rr))
    assert (int(r.max())+1)*(int(rr.max())+1)<2**63
    dif=j[:,None]-k[None,:];su=j[:,None]+k[None,:];assert np.all(dif!=0)
    sn=lambda v:(v%8==2).astype(np.int64)-(v%8==6).astype(np.int64)
    def term(num,den):
        num=num*np.where(den<0,-1,1);den=abs(den)
        return np.minimum(kl*num,ku*num)//den,ceildiv(np.maximum(kl*num,ku*num),den)
    lo,hi=term(sn(dif),dif); l,u=term(((-1)**p)*sn(su),su);lo+=l;hi+=u
    assert np.all(lo<=hi) and max(np.max(abs(lo)),np.max(abs(hi)))<=D
    pl=(r[:,None]*rr[None,:])//R;pu=ceildiv((r[:,None]+1)*(rr[None,:]+1),R)
    assert int(pu.max())*D<2**63
    lower=np.where(lo>=0,lo*pl,lo*pu)//R;upper=ceildiv(np.where(hi>=0,hi*pu,hi*pl),R)
    assert int(max(np.max(abs(lower)),np.max(abs(upper))))*S<2**63
    ml=(lower*S)//D;mh=ceildiv(upper*S,D);mid=(ml+mh)//2
    err=np.maximum(mid-ml,mh-mid)
    assert int(err.max())*max(err.shape)<2**63
    return mid,np.sum(err,axis=1,dtype=np.int64),int(np.max(np.sum(err,axis=0,dtype=np.int64)))

counts=[]
import sys
for p in ([int(sys.argv[1])] if len(sys.argv)>1 else (0,1)):
    j=z[f'j{p}'];w=z[f'b{p}'];k=a[f'j{p}'];al=a[f'a{p}'];m=len(j)
    assert np.all(j>=1024)&np.all(k>=1024)&np.all(j%2==p)&np.all(k%2==p)
    assert np.all(j[1:]>j[:-1])&np.all(k[1:]>k[:-1])&np.all(w>0)&np.all(w<16*W)&np.all(al>0)&np.all(al<W)
    assert not np.intersect1d(j,k).size
    M,eta=interval_matrix(j,w,p)
    # C=T*U sqrt(alpha); ||C||<=sqrt(max b)<4 (Parseval and orthogonal circle projection).
    rowerr=np.zeros(m,dtype=np.int64);colerr=0;prod=np.zeros((m,m),dtype=np.int64);sq=0
    for l in range(0,len(k),512):
        C,rs,cs=cross_interval(j,w,k[l:l+512],al[l:l+512],p)
        assert int(rowerr.max())+int(rs.max())<2**63
        rowerr+=rs;colerr=max(colerr,cs)
        sq+=square_bound(C,1);assert sq<2**63
        prod+=exact_dot(C,C.T)
    er=int(rowerr.max())*colerr;rho=F(isqrt(er)+(isqrt(er)**2<er),S)
    # exact CC^T approx error <= (8+rho)rho. Grid product floor adds <=m/S.
    assert int(w.max())<10*W
    errK=rho*(7+rho)+F(m,S)
    K=prod//S;del prod
    # AU exact exterior trial: H=w(diag(b)-M-K)w, L=wK.
    q=np.array([min(S,isqrt(S*S*W//int(v))) for v in w],dtype=np.int64)
    assert all(int(r)**2*int(v)<=S*S*W for r,v in zip(q,w))
    H=-M-K
    H.flat[::m+1]+=np.array([int(v)*S//W for v in w],dtype=np.int64)
    assert int(np.max(abs(H)))*S<2**63
    H=(H*q[:,None])//S
    assert int(np.max(abs(H)))*S<2**63
    H=(H*q[None,:])//S
    H=np.minimum(H,H.T)
    errH=eta+errK+F(2*m+1,S)
    Lext=(q[:,None]*K)//S
    errL=errK+F(m,S)
    # Arbitrary proposed exterior dual trial V; floating point not trusted.
    degree=int(sys.argv[2]) if len(sys.argv)>2 else 2
    J=-H.astype(float)/S;J.flat[::m+1]+=1
    vf=Lext.astype(float)/S; lf=vf.copy()
    for _ in range(degree-1):vf=lf+J@vf
    del J,lf
    U=S//2
    V=np.rint(vf*U).astype(np.int64);del vf
    nv=F(norm_bound(V),U)
    HV=exact_dot(H,V)//U
    cross=exact_dot(V.T,Lext)
    quad=exact_dot(V.T,HV)
    gain=(2*(cross+cross.T)-quad-quad.T)//(2*U)
    errgain=2*nv*errL+nv*nv*errH+nv*F(m,S)+F(m,S)
    print('AU trial degree',degree,'norm',float(nv),'errH',float(errH),'errL',float(errL),'gain error',float(errgain),flush=True)
    M-=K;M-=gain
    eta+=errK+errgain
    del K,Lext,H,V,HV,cross,quad,gain
    assert np.array_equal(M,M.T)
    print('AU parity',p,'surplus columns',len(k),'cross norm error',rho,float(rho),'total matrix error',eta,float(eta),flush=True)
    ev,V=eigh(M.astype(float)/S,driver='evd',check_finite=False)
    keep=(ev<=float(F(997,1000)-eta-F(1,1000)));ev=ev[keep];V=V[:,keep];dim=len(ev)
    print('proposal dimension',dim,'max eig',ev[-1],flush=True)
    Q=np.rint(V*S).astype(np.int64);lam=np.rint(ev*S).astype(np.int64);del V
    gram=exact_dot(Q.T,Q);gram.flat[::dim+1]-=S*S
    delta=F(norm_bound(gram),S*S);del gram
    res=exact_dot(M,Q)-Q*lam;eps=F(norm_bound(res),S*S);del res
    L=F(int(max(abs(lam))),S);assert delta<1
    beta=(1+delta)*(L+eps+eta)/(1-delta)
    print('AU delta',delta,'eps',eps,'lambda',L,'certified beta',beta,float(beta),flush=True)
    assert beta<F(997,1000)
    count=m-dim+512;counts.append(count)
    print('AU PASS parity',p,'absorbed dimension',dim,'constraints',count,flush=True)
    del M,Q
assert sum(counts)<(2565 if len(counts)==2 else 1278 if p==0 else 1287)
print('AU PASS conditional index upper bound',sum(counts),counts,'margin >=1/2000 in positive energy metric',flush=True)
