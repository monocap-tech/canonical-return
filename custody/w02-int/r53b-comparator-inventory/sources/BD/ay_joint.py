#!/usr/bin/env python3
"""AY joint deficit and surplus inverse with original signed arithmetic factors."""
from pathlib import Path
exec(Path('au_exterior.py').read_text().split('counts=[]\nimport sys')[0])
from scipy.linalg import cho_factor,cho_solve
import sys,os,gc
S=2**26; U=2**21
p=int(sys.argv[1]);hj=z[f'j{p}'];hw=z[f'b{p}'];hk=a[f'j{p}'];ha=a[f'a{p}']
low=np.load('aw_low_bounds.npz')['d'];pl=np.arange(1 if p else 2,1024,2,dtype=np.int64)
lj=pl[2*low[pl]<W];lw=W-2*low[lj];lk=pl[2*low[pl]>W];la=np.array([(int(2*low[i])-W)*W//int(2*low[i]) for i in lk],dtype=np.int64)
assert len(lj)==452 and len(lk)==[59,60][p] and np.all(la>0)
j=np.r_[lj,hj];w=np.r_[lw,hw];k=np.r_[lk,hk];al=np.r_[la,ha];m=len(j);n=len(k)
assert int(al.max())*24<23*W and int(w.max())<50*W
assert np.all(j>0)&np.all(k>0)&np.all(j%2==p)&np.all(k%2==p)&np.all(j[1:]>j[:-1])&np.all(k[1:]>k[:-1])&np.all(w>0)&np.all(al>0)
assert not np.intersect1d(j,k).size
M,eta=interval_matrix(j,w,p)
CT=np.empty((n,m),dtype=np.int32);rowerr=np.zeros(m,dtype=np.int64);colerr=0
for l in range(0,n,256):
 v,rs,cs=cross_interval(j,w,k[l:l+256],al[l:l+256],p)
 assert np.max(abs(v))<2**31;CT[l:l+len(v.T)]=v.T;rowerr+=rs;colerr=max(colerr,cs)
er=int(rowerr.max())*colerr;rho=F(isqrt(er)+(isqrt(er)**2<er),S)
print('AV cross',p,n,m,'rho',rho,float(rho),'etaM',float(eta),flush=True)
roots=np.array([isqrt(int(x)*R*R//W) for x in al],dtype=np.int64)
assert all(int(r)**2*W<=int(x)*R*R<(int(r)+1)**2*W for r,x in zip(roots,al))
assert (int(roots.max())+1)**2<2**63

def hblock(l,e):
 x=k[l:e,None];y=k[None,:];dif=x-y;su=x+y
 sn=lambda v:(v%8==2).astype(np.int64)-(v%8==6).astype(np.int64)
 def term(num,den):
  num=num*np.where(den<0,-1,1);den=np.maximum(abs(den),1)
  return np.minimum(kl*num,ku*num)//den,ceildiv(np.maximum(kl*num,ku*num),den)
 lo,hi=term(sn(dif),dif);ll,hh=term(((-1)**p)*sn(su),su);lo+=ll;hi+=hh
 lo+=(dif==0)*(D//2);hi+=(dif==0)*(D//2)
 assert np.all(lo<=hi) and max(np.max(abs(lo)),np.max(abs(hi)))<=D
 r=roots[l:e,None];rr=roots[None,:];pl=r*rr//R;pu=ceildiv((r+1)*(rr+1),R)
 assert int(pu.max())*D<2**63
 lower=np.where(lo>=0,lo*pl,lo*pu)//R;upper=ceildiv(np.where(hi>=0,hi*pu,hi*pl),R)
 assert int(max(np.max(abs(lower)),np.max(abs(upper))))*S<2**63
 ml=lower*S//D;mh=ceildiv(upper*S,D)
 for i in range(l,e):
  dl=(W-int(al[i]))*S;ml[i-l,i]+=dl//W;mh[i-l,i]+=-(-dl//W)
 mid=(ml+mh)//2;err=np.maximum(mid-ml,mh-mid)
 assert int(err.max())*n<2**63 and np.max(abs(mid))<2**31
 return mid,int(np.max(np.sum(err,axis=1,dtype=np.int64)))
fn=f'hgrid{p}.tmp';Hgrid=np.memmap(fn,dtype=np.int32,mode='w+',shape=(n,n))
Hf=np.empty((n,n),dtype=np.float64,order='F');he=0
for l in range(0,n,128):
 h,er=hblock(l,min(n,l+128));he=max(he,er);Hgrid[l:l+len(h)]=h;Hf[l:l+len(h)]=h/S
Hgrid.flush();eh=F(he,S)
for l in range(0,n,128):assert np.array_equal(Hgrid[l:l+128],Hgrid[:,l:l+128].T)
print('AV H constructed error',eh,float(eh),flush=True)
cf=cho_factor(Hf,lower=True,overwrite_a=True,check_finite=False);assert np.shares_memory(cf[0],Hf)
V=np.empty((n,m),dtype=np.int32)
for l in range(0,m,256):
 vv=cho_solve(cf,CT[:,l:l+256].astype(float)/S,check_finite=False)
 vv=np.rint(vv*U);assert np.all(np.isfinite(vv)) and np.max(abs(vv))<2**31;V[:,l:l+256]=vv.astype(np.int32)
del cf,Hf,vv;gc.collect()
rmax=0;csum=np.zeros(m,dtype=np.int64);vsqvec=np.zeros(m,dtype=np.int64)
assert int(np.max(abs(V)))**2*n<2**63 and int(np.max(abs(V)))*max(m,n)<2**63
for l in range(0,n,128):
 vi=V[l:l+128].astype(np.int64);rmax=max(rmax,int(np.max(np.sum(abs(vi),axis=1))));csum+=np.sum(abs(vi),axis=0);vsqvec+=np.sum(vi*vi,axis=0)
rr=rmax*int(csum.max());nv=F(isqrt(rr)+(isqrt(rr)**2<rr),U);vsq=int(vsqvec.max())
Vf=V.astype(float);colsum=np.zeros(m,dtype=np.int64);maxrow=0
print('AV trial norm',nv,float(nv),flush=True)
for l in range(0,n,256):
 hi=Hgrid[l:l+256].astype(np.int64);hsq=square_bound(hi,1);assert hsq*vsq<2**106
 dot=hi.astype(float)@Vf;assert np.all(abs(dot)<2**53) and np.all(dot==dot.astype(np.int64))
 res=dot.astype(np.int64)-CT[l:l+len(hi)].astype(np.int64)*U
 assert int(np.max(abs(res)))*max(n,m)<2**63
 maxrow=max(maxrow,int(np.max(np.sum(abs(res),axis=1,dtype=np.int64))));colsum+=np.sum(abs(res),axis=0,dtype=np.int64)
rr=maxrow*int(colsum.max());er0=F(isqrt(rr)+(isqrt(rr)**2<rr),S*U)
del Hgrid;os.remove(fn)
reserr=er0+eh*nv+rho;errgain=rho*nv+nv*reserr+F(m,S)
print('AV exact grid residual',er0,float(er0),'true residual',float(reserr),'gain error',float(errgain),flush=True)
csq=0
for l in range(0,m,128):csq=max(csq,square_bound(CT[:,l:l+128].T.astype(np.int64),1))
assert csq*vsq<2**106
G=np.empty((m,m),dtype=np.int64)
for l in range(0,m,256):
 dot=CT[:,l:l+256].T.astype(float)@Vf
 assert np.all(abs(dot)<2**53) and np.all(dot==dot.astype(np.int64));G[l:l+len(dot)]=dot.astype(np.int64)
del CT
assert int(np.max(abs(G)))*2<2**63
M-=(G+G.T)//(2*U);del G
eta+=errgain;assert np.array_equal(M,M.T)
print('AV total error',eta,float(eta),flush=True)
# J0=(lambda-A)/4, ||J0||<=lambda/2<4, hence J0 P J0 <= 4 J0 <= B.
# The rank-r correction uses F=U_ar* T and G=U_ar* R, U_ar=J0 synthesis of carriers.
# For arbitrary surplus trial V, adding arithmetic trial (F-GV)/17 gives extra gain >= (F-GV)^*(F-GV)/17.
import ax_arithmetic as ar
assert F(399,100)<4 and 4<F(24,5)
count=int(os.environ.get('AY_HIGH','256')); nlow=int(os.environ.get('AY_LOW','128'))
carr=np.sort(np.r_[hj[np.argsort(hw)[-count:]],lj[np.argsort(lw)[-nlow:]]]);assert len(np.unique(carr))==count+nlow
ar.prepare(np.concatenate([carr,j,k]))
SA=ar.SAX; assert SA==2**25

def rcross(ids,weights):
    out=np.empty((len(carr),len(ids)),dtype=np.int64);rs=np.zeros(len(carr),dtype=np.int64);cc=0
    for l in range(0,len(ids),256):
        x,r,c=ar.slack_cross(carr,np.full(len(carr),W,dtype=np.int64),ids[l:l+256],p,weights[l:l+256]);out[:,l:l+x.shape[1]]=x;rs+=r;cc=max(cc,int(c.max()))
    e=int(rs.max())*cc;return out,F(isqrt(e)+(isqrt(e)**2<e),SA)
Fmat,ef=rcross(j,w); Gmat,eg=rcross(k,al)
print('AY arithmetic factors enclosed',len(carr),'errors',float(ef),float(eg),flush=True)
assert square_bound(Gmat,1)*vsq<2**106
GV=Gmat.astype(float)@Vf
assert np.all(abs(GV)<2**53) and np.all(GV==GV.astype(np.int64))
Lmat=Fmat-GV.astype(np.int64)//U
del GV,Vf,V,Gmat,Fmat
def ceilroot(v):return isqrt(v)+(isqrt(v)**2<v)
el=ef+eg*nv+F(ceilroot(Lmat.size),SA)
nl=F(norm_bound(Lmat),SA)
gain=exact_dot(Lmat.T,Lmat)
assert 2*int(np.max(abs(gain)))<2**63
M-= (2*gain)//(17*SA)
eta+=el*(2*nl+el)/17+F(m,S)
print('AY joint trial error after arithmetic',float(eta),'L norm',float(nl),'L error',float(el),flush=True)
del gain,Lmat
assert np.array_equal(M,M.T)
ev,V=eigh(M.astype(float)/S,driver='evd',check_finite=False)
keep=ev<=float(F(997,1000)-eta-F(2,1000));ev=ev[keep];V=V[:,keep];dim=len(ev)
print('AY proposal dimension',dim,'max eigenvalue',ev[-1],flush=True)
Qs=2**24;Q=np.rint(V*Qs).astype(np.int64);lam=np.rint(ev*S).astype(np.int64);del V
gram=exact_dot(Q.T,Q);gram.flat[::dim+1]-=Qs*Qs
delta=F(norm_bound(gram),Qs*Qs);del gram
res=exact_dot(M,Q)-Q*lam;eps=F(norm_bound(res),S*Qs);del res
L=F(int(max(abs(lam))),S);assert delta<1
beta=(1+delta)*(L+eps+eta)/(1-delta)
print('AY beta',beta,float(beta),'delta',float(delta),'eps',float(eps),flush=True)
assert beta<F(997,1000)
count=m-dim+(1 if p==0 else 0)
print('AY PASS parity',p,'joint absorbed dimension',dim,'constraints',count,flush=True)
