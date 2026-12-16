"""Check the AZ full surplus trial using exact binary64 integer dots.
Every dot checked by absolute Cauchy range; Numba grids from az_prepare.py.
"""
from pathlib import Path
exec(Path('au_exterior.py').read_text().split('counts=[]\nimport sys')[0])
from time import monotonic
S=2**26;U=2**21
H=np.load('az_H.npy',mmap_mode='r');CT=np.load('az_C.npy',mmap_mode='r');V=np.load('az_V.npy',mmap_mode='r');M=np.load('az_M.npy').astype(np.int64);n,m=CT.shape
eta=F(Path('az_M.err').read_text());rho=F(Path('az_C.err').read_text());eh=F(Path('az_H.err').read_text())
assert (n,m)==(12619,5080) and H.shape==(n,n) and V.shape==(n,m) and M.shape==(m,m)
def ceilroot(v):return isqrt(v)+(isqrt(v)**2<v)
rmax=0;csum=np.zeros(m,dtype=np.int64);vsqvec=np.zeros(m,dtype=np.int64)
assert int(np.max(abs(V)))**2*n<2**63 and int(np.max(abs(V)))*max(m,n)<2**63
for l in range(0,n,256):
    vi=V[l:l+256].astype(np.int64);rmax=max(rmax,int(np.max(np.sum(abs(vi),axis=1))));csum+=np.sum(abs(vi),axis=0);vsqvec+=np.sum(vi*vi,axis=0)
nv=F(ceilroot(rmax*int(csum.max())),U);vsq=int(vsqvec.max())
assert vsq*vsq<2**106
Vi=np.asfortranarray(V,dtype=np.int64);t=monotonic();maxrow=0
for l in range(0,m,256):
    dot=checked_dot(Vi[:,l:l+256].T,Vi,vsq,vsq)
    assert np.all(abs(dot)<2**53) and np.all(dot==dot.astype(np.int64))
    di=dot.astype(np.int64);assert int(np.max(abs(di)))*m<2**63
    maxrow=max(maxrow,int(np.max(np.sum(abs(di),axis=1,dtype=np.int64))))
nv=min(nv,F(ceilroot(maxrow),U));print('AZ V norm',nv,float(nv),'elapsed',monotonic()-t,flush=True)
colsum=np.zeros(m,dtype=np.int64);maxrow=0
for l in range(0,n,256):
    hi=H[l:l+256].astype(np.int64);hsq=square_bound(hi,1);assert hsq*vsq<2**106
    dot=checked_dot(hi,Vi,hsq,vsq);assert np.all(abs(dot)<2**53) and np.all(dot==dot.astype(np.int64))
    res=dot.astype(np.int64)-CT[l:l+len(hi)].astype(np.int64)*U
    assert int(np.max(abs(res)))*max(n,m)<2**63
    maxrow=max(maxrow,int(np.max(np.sum(abs(res),axis=1,dtype=np.int64))));colsum+=np.sum(abs(res),axis=0,dtype=np.int64)
er0=F(ceilroot(maxrow*int(colsum.max())),S*U)
reserr=er0+eh*nv+rho;errgain=rho*nv+nv*reserr+F(m,S)
print('AZ base grid residual',er0,'true residual',reserr,float(reserr),'gap bound',24*reserr**2,'elapsed',monotonic()-t,flush=True)
G=np.empty((m,m),dtype=np.int64)
for l in range(0,m,256):
    ci=CT[:,l:l+256].T.astype(np.int64);assert square_bound(ci,1)*vsq<2**106
    dot=checked_dot(ci,Vi,square_bound(ci,1),vsq)
    assert np.all(abs(dot)<2**53) and np.all(dot==dot.astype(np.int64));G[l:l+len(dot)]=dot.astype(np.int64)
assert int(np.max(abs(G)))*2<2**63
M-=(G+G.T)//(2*U);eta+=errgain
assert np.array_equal(M,M.T)
np.savez('az_base.npz',M=M,eta=str(eta),nv=str(nv),reserr=str(reserr),vsq=vsq)
print('AZ base enclosed',eta,float(eta),'elapsed',monotonic()-t,flush=True)
