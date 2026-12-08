#!/usr/bin/env python3
"""AY constants and the precise extent of the joint low/high input arrays.
This does not verify any operator identity or spectral sign.
"""
from fractions import Fraction as F
import numpy as np
lam=F(399,50)
assert lam/2<4
assert 4<F(24,5)
assert 1+F(12,5)*lam<21
assert F(24,5)/21==F(8,35)
assert F(1,24)>0
z=np.load('aq_deficits.npz');a=np.load('as_surplus.npz');d=np.load('aw_low_bounds.npz')['d'];W=10**8
for p in (0,1):
    ids=np.arange(1 if p else 2,1024,2,dtype=np.int64)
    low=ids[2*d[ids]<W]; high=ids[2*d[ids]>W]
    assert len(low)==452 and len(high)==[59,60][p]
    assert len(low)+len(high)==len(ids)
    n=len(z[f'j{p}'])+len(low);m=len(a[f'j{p}'])+len(high)
    assert (n,m)==[(5080,12619),(5143,12811)][p]
    print('AY joint parity',p,'deficit',n,'surplus',m,'constant exclusions',int(p==0))
print('AY exact-rational constants PASS; no spectral sign claimed by this script')
