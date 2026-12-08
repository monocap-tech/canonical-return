from pathlib import Path
import hashlib,numpy as np
from fractions import Fraction as F
from bn_energy import I,D,pi,sqrtint
root=Path(__file__).resolve().parent
for p in ['bn','bm','bl','bk']:
 folder=root.parent/('cr_int_t1d_'+p);lines=(folder/(p+'_sha256.txt')).read_text().splitlines()
 for line in lines:
  h,n=line.split();assert hashlib.sha256((folder/n).read_bytes()).hexdigest()==h,n
 print(p,len(lines),'inherited hashes PASS')
for p,par in enumerate(['even','odd']):
 o=np.load(root/(par+'_overlap.npz'));a=np.load(root/(par+'_joint.npz'));z=np.load(root/(par+'_normalization.npz'));h=np.load(root/(par+'_head.npz'));t=np.load(root/(par+'_tail.npz'));q=np.load(root.parent/'cr_int_t1d_bn'/(par+'_extension_energy.npz'))
 assert F(str(o['error']))<F(3,10**71);assert F(str(a['rho']))<F(2,10**67);assert F(str(a['coefficient_error']))<F(3,10**66)
 assert F(str(z['relative_error']))<F(1,10**6) if p==0 else F(str(z['relative_error']))<F(22,10**6)
 assert F(str(z['coefficient_error']))<F(2,10**37);assert F(str(h['lift_error']))<F(5,10**36);assert F(str(h['upper']))<13
 # independent rectangular/square signed-entry overlap checks, as BN.
 eta=F(str(h['action_error']));s=int(h['scale']);indices=h['indices'];ns=q['indices'];R=h['action'];Qlo=q['lo'];Qhi=q['hi'];QS=int(q['scale']);count=0
 for i,n in enumerate(ns):
  if n not in indices:continue
  k=int(np.where(indices==n)[0][0]);r=(F(1,4)+(pi*p/4)**2)/(F(1,4)+(pi*int(n)/4)**2);mass=sqrtint(2);mb=I(2) if p==0 else sqrtint(2)
  for j in range(len(ns)):
   a0=F(int(R[k,j]),s);b0=F(int(R[0,j]),s);v=mass*I(a0-eta,a0+eta)-r*mb*I(b0-eta,b0+eta);x=I(F(int(Qlo[i,j]),QS),F(int(Qhi[i,j]),QS));assert max(v.l,x.l)<=min(v.h,x.h),(par,n,j);count+=1
 print(par,count,'high precision signed rectangular/square overlap checks PASS')
 limits={2**14:F(132 if p==0 else 114,10**9),2**16:F(4,10**13),2**18:F(14 if p==0 else 13,10**19),2**20:F(53 if p==0 else 46,10**25)}
 for N,upper in limits.items():
  val=F(str(t['tail'][list(t['cutoff']).index(N)]));assert val<upper;print(par,N,'tail exact inequality PASS',float(val))
print('BO recorded rational acceptance and custody PASS')
