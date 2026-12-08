"""Independent Python-integer check of accelerated Gram entries, including diagonals.
Sampling is diagnostic; full enclosure comes from az_prepare's checked kernel.
"""
import numpy as np
from fractions import Fraction as F
from math import isqrt, floor, ceil
from random import Random
D=10**9;R=W=10**8;S=2**26;K0=636619772;K1=636619773
z=np.load('aq_deficits.npz');a=np.load('as_surplus.npz');low=np.load('aw_low_bounds.npz')['d'];pl=np.arange(1,1024,2,dtype=np.int64)
lj=pl[2*low[pl]<W];lk=pl[2*low[pl]>W];j=np.r_[lj,z['j1']];k=np.r_[lk,a['j1']];w=np.r_[W-2*low[lj],z['b1']];al=np.r_[[int((2*int(low[i])-W)*W//(2*int(low[i]))) for i in lk],a['a1']]
assert (len(j),len(k))==(5143,12811)
def term(x):
    if not x:return (0,0)
    s={2:1,6:-1}.get(x%8,0);v=[F(s*K0,x),F(s*K1,x)];return floor(min(v)),ceil(max(v))
def entry(j,k,b,c,d=None):
    j,k,b,c=map(int,(j,k,b,c));l,h=term(j-k);l1,h1=term(j+k);l-=h1;h-=l1
    if j==k:l+=D//2;h+=D//2
    r=isqrt(b*R*R//W);s=isqrt(c*R*R//W);pl=r*s//R;pu=ceil(F((r+1)*(s+1),R));q=[F(x*y,R) for x in (l,h) for y in (pl,pu)];l=floor(min(q));h=ceil(max(q));lo=floor(F(l*S,D));hi=ceil(F(h*S,D))
    if d is not None and j==k:lo+=floor(F(int(d)*S,W));hi+=ceil(F(int(d)*S,W))
    return (lo+hi)//2
rng=Random(20261124)
for name,x,y,b,c,diag in [('M',j,j,w,w,None),('C',k,j,al,w,None),('H',k,k,al,al,W-al)]:
    grid=np.load('az_'+name+'.npy',mmap_mode='r');N,K=grid.shape
    pairs=[(rng.randrange(N),rng.randrange(K)) for _ in range(2000)]
    if name!='C':pairs.extend((i,i) for i in range(N))
    for u,v in pairs:assert int(grid[u,v])==entry(x[u],y[v],b[u],c[v],None if diag is None else diag[u])
    print('AZ spotcheck',name,'PASS',len(pairs),'entries (diagnostic)')
