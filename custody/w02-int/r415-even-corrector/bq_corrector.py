"""New exact constraint- and moment-null corrector modes; proposal selected from BP residual."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np,sys
from bn_energy import I,D,pi,psi,logi,sqrtint,trig,e2
root=Path(__file__).resolve().parent;bk=root.parent/'cr_int_t1d_bk';bo=root.parent/'cr_int_t1d_bo';p=int(sys.argv[1]);par=['even','odd'][p];S=10**60
obj=lambda a:np.vectorize(int,otypes=[object])(a)
def norm(a,s=1):
 k=sum(int(v)**2 for v in a.flat);r=isqrt(k);return F(r+(r*r<k),s)
def fl(a,s):return np.array(a,float)/float(s)
def rnd(a):return np.vectorize(lambda v:int(F(float(v))*S),otypes=[object])(a)
ci=lambda a,b:-((-a)//b)
a=np.load(bk/par/'physical_dictionary.npz');e=np.load(bk/par/'exceptional.npz');j=a['indices'];weights=a['weights'];E=e['E'].astype(object);ES=int(e['scale']);ws=int(a['weight_scale']);new=np.load(root/(par+'_new.npy'));old=np.load(bo/(par+'_joint.npz'));ns=old['indices'];d=E.shape[1];assert len(new)==len(set(new)) and not np.intersect1d(new,ns).size and all(new%2==p) and p not in new
# same directed overlap formula as BO, reduced to new columns.
const=[4/pi,2*sqrtint(2)/pi];clo=[v.l*S//D for v in const];chi=[ci(v.h*S,D) for v in const]
def term(k):
 if k==0:return S,S
 t=k%8;sg=(1 if 1<=t<=3 else -1 if 5<=t<=7 else 0)*(1 if k>0 else -1);l,h=clo[t%2],chi[t%2];return (sg*l if sg>=0 else sg*h)//abs(k),ci(sg*h if sg>=0 else sg*l,abs(k))
def mul(l,h,a,b):
 v=(l*a,l*b,h*a,h*b);return min(v)//S,ci(max(v),S)
rt=isqrt(2*S*S);w=[isqrt(int(v)*S*S//ws) for v in weights]
def raw(jj,n,i):
 if not p and jj==0:l,h=(rt,rt+1) if n==0 else (0,0)
 else:
  l,h=term(jj-2*n);u,v=term(jj+2*n);l,h=(l+u,h+v) if not p else (l-v,h-u)
  if ((n+p)//2)%2:l,h=-h,-l
 return mul(l,h,w[i],w[i]+1)
rr=[]
for n in new:
 v=(F(1,4)+(p*pi/4)**2)/(F(1,4)+(int(n)*pi/4)**2);rr.append((v.l*S//D,ci(v.h*S,D)))
mid=np.empty((len(j),len(new)),object);maxrad=0
for i,jj in enumerate(j):
 l0,h0=raw(int(jj),p,i)
 for k,n in enumerate(new):
  l,h=raw(int(jj),int(n),i);a,b=mul(l0,h0,*rr[k]);l,h=l-b,h-a;m=(l+h)//2;mid[i,k]=m;maxrad=max(maxrad,m-l,h-m)
Hn=(E.T@mid)//ES;ehn=F(max(d,len(new)))*(F(max(sum(abs(int(v)) for v in E[:,k]) for k in range(d))*maxrad,ES*S)+F(1,S))
# original four BM moments with the same scales and tail as BO.
W=4096;nn=[p]+list(map(int,new));w=[pi*n/4 for n in nn];assert all(x.h<W*D for x in w);pp={}
for a in range(2,55):
 if all(a%i for i in range(2,isqrt(a)+1)):
  k=a
  while k<=54:pp[k]=a;k*=a
wt=[(logi(I(a))/sqrtint(k),logi(I(k))) for k,a in pp.items()];assert len(wt)==24
h0=[];h1=[]
for idx,x in zip(nn,w):
 dj=x*psi(idx)[2]/2+sum((a*x*trig(x*s,1) for a,s in wt),I(0))
 h0.append(dj+sum(((-1)**p*F(4*k+1,2)**2*e2**(4*k+1)/(F(4*k+1,2)**2+x*x) for k in range(1,40)),I(0)))
 h1.append(dj*x*x-sum(((-1)**p*F(4*k+1,2)**4*e2**(4*k+1)/(F(4*k+1,2)**2+x*x) for k in range(1,40)),I(0)))
assert (e2**4*F(163,161)**2).h<D//2
h0=[v.widen((2*e2**161).h) for v in h0];h1=[v.widen((2*F(161,2)**2*e2**161).h) for v in h1];rr=[(F(1,4)+w[0]**2)/(F(1,4)+x*x) for x in w[1:]];raw=[[I(1) for x in w],[x/W for x in h0],[x*x/W**2 for x in w],[x/W**3 for x in h1]]
mm=[[row[i+1]-rr[i]*row[0] for i in range(len(nn)-1)] for row in raw];ml=np.array([[v.l*S//D for v in row] for row in mm],object);mh=np.array([[ci(v.h*S,D) for v in row] for row in mm],object);Mn=(ml+mh)//2;emn=norm(np.maximum(Mn-ml,mh-Mn),S)
# Build P = [F*V_old; moment(V_old)]. For arbitrary rational V with PV invertible,
# C=V(PV)^-1 P_new gives exact constraint/moment cancellation of V_new - V_old C.
h=np.load(bo/(par+'_overlap.npz'));assert np.array_equal(h['indices'],ns);H=obj(h['H'])*S//int(h['scale']);M=obj(old['M'])*S//int(old['scale']);P=np.vstack([H,M]);Pn=np.vstack([Hn,Mn]);ep=F(str(h['error']))+F(str(old['Merror']))+F(P.size,S);en=ehn+emn
V=rnd(np.linalg.pinv(fl(P,S)));nv=norm(V,S);PV=P@V;A=PV//S;I0=np.eye(len(P),dtype=object)*S;R=I0.copy()
for _ in range(5):R=R@(2*I0-A@R//S)//S
# Z=V R /S^2 as exact rational right-inverse proposal; ||P Z-I||<1 implies PV invertible.
Z=V@R;zs=S*S;nz=norm(Z,zs);rho=norm(P@Z-I0*zs,S*zs)+ep*nz;assert rho<F(1,100)
Cbar=Z@Pn;C=Cbar//zs;nc=norm(C,S)
# Cbar/(zs*S) lies in range Z exactly; the rounded center need not.
# Bound the true error using the unrounded range-restricted center, then add rounding.
ncb=norm(Cbar,zs*S);roundC=norm(Cbar-C*zs,zs*S)
res=norm(P@Cbar-Pn*S*zs,S*S*zs)+ep*ncb+en;ec=nz*res/(1-rho)+roundC
# Exact C is defined by Z(P Z)^-1 P_new (equiv V(PV)^-1 P_new).
U=np.vstack([-C,np.eye(len(new),dtype=object)*S]);assert ec<F(1,10**30)
print(par,'new overlap error',float(ehn),'new moment error',float(emn),'right inverse norm',float(nz),'rho',float(rho),'corrector coefficient norm',float(norm(U,S)+ec),'coefficient error',float(ec),flush=True)
np.savez_compressed(root/(par+'_corrector.npz'),indices=np.r_[ns,new],new=new,coefficient=np.array(U,str),coefficient_scale=str(S),coefficient_error=str(ec),roundC=str(roundC),P=np.array(P,str),Pn=np.array(Pn,str),Perror=str(ep),Pnerror=str(en),Z=np.array(Z,str),Zscale=str(zs),rho=str(rho),C=np.array(C,str),error=str(ec))
print(par,'exact residual-driven moment-null complement correctors PASS',flush=True)
