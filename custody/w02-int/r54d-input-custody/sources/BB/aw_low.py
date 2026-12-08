#!/usr/bin/env python3
"""AV low-index census: lift blanket exclusions wherever hybrid d_j >= 1/2.
No low deficit included in high inverse; those indices remain constrained.
"""
from pathlib import Path
exec(Path('aq_scan.py').read_text().split('weights=[]; tables=[]')[0])
# AQ phase arithmetic and all 24 weights, low indices only.
j=np.arange(1024,dtype=np.int64);val=np.zeros(len(j),dtype=np.int64);ws=[]
for n,base in sorted(p.pp.items()):
 lo,hi=p.logn(base);root=isqrt(n*10**40)
 a=(lo*10**20*D/(root+1))//1;b=-((-hi*10**20*D/root)//1)
 assert 0<a<=b and b-a<=1 and b<D
 w=2*b;ws.append(w);cl,sl=table(n,1,1024)
 assert 2*D*(D+16*R+100)<2**63
 val+=(w*cl)//D
assert len(ws)==24 and sum(ws)<25*D
# Same conservative AQ phase error; direct phase table needs no high-index product.
assert F(25,4000)+F(24*3,D)<F(1,150)
slack=-((-D*F(1,150))//1)
ds=[]
t=F(129,4); counts=[0,0]; good=[[],[]]; low_margin=None
for i in range(1024):
 x=F(i)*g.pil/16
 # positive digamma terms increasing in x; decreasing tail in j >=32.
 s=sum((x*x/((F(k)+F(1,4))*((F(k)+F(1,4))**2+x*x)) for k in range(32)),F())
 a=1+(x/t)**2; a=F(a*10**9//1,10**9);assert a>=1
 gam=g.mlo+s+g.logq(a)[0]/2
 # integral tail from t (no asymptotic extrapolation at low frequencies).
 d=gam-F(2,5)*F(int(val[i])+slack,D)-F(3,5)*F(399,50)
 ds.append(d)
 if d>=F(1,2):
  good[i%2].append(i); counts[i%2]+=1
  mar=d-F(1,2);low_margin=mar if low_margin is None else min(low_margin,mar)
print('AV LOW PASS: positive baseline modes',counts,'remaining low exclusions',[512-x for x in counts],flush=True)
print('minimum released surplus lower diagnostic',float(low_margin),flush=True)
assert low_margin>0 and all(x>0 for x in counts)
np.savez('av_low_release.npz',j0=np.array(good[0],dtype=np.int64),j1=np.array(good[1],dtype=np.int64))

np.savez("aw_low_bounds.npz",d=np.array([int(x*10**8//1) for x in ds],dtype=np.int64))
