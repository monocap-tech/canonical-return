"""Construct a proposed surplus inverse on the enclosed AZ grids.
No spectral claim is made by this script; later verify the grid residual.
"""
import numpy as np
from scipy.linalg import cho_factor,cho_solve
from time import monotonic
from pathlib import Path
S=2**26; U=2**21
H=np.load('az_H.npy',mmap_mode='r');CT=np.load('az_C.npy',mmap_mode='r');n,m=CT.shape
assert (n,m)==(12811,5143) and H.shape==(n,n)
t=monotonic();Hf=np.empty((n,n),dtype=np.float64,order='F')
for l in range(0,n,256):Hf[l:l+256]=H[l:l+256]/S
cf=cho_factor(Hf,lower=True,overwrite_a=True,check_finite=False);assert np.shares_memory(cf[0],Hf)
print('AZ proposal factor done',monotonic()-t,flush=True)
V=np.lib.format.open_memmap('az_V.npy',mode='w+',dtype=np.int32,shape=(n,m))
for l in range(0,m,256):
    vv=cho_solve(cf,CT[:,l:l+256].astype(float)/S,check_finite=False)
    vv=np.rint(vv*U);assert np.all(np.isfinite(vv)) and np.max(abs(vv))<2**31;V[:,l:l+vv.shape[1]]=vv.astype(np.int32)
V.flush();print('AZ proposal solve done',monotonic()-t,flush=True)
