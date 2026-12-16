from pathlib import Path
exec(Path('au_exterior.py').read_text().split('counts=[]\nimport sys')[0])
from scipy.linalg import cho_factor,cho_solve
import gc,time
S=2**26; SA=2**25; U=2**21; c=F(8,35)
def root(x):return isqrt(x)+(isqrt(x)**2<x)
def split(A,B):
    if square_bound(A,1)*square_bound(B,0)<2**106:return exact_dot(A,B)
    r=2**13; hi=exact_dot(A//r,B);lo=exact_dot(A%r,B)
    assert int(np.max(abs(hi)))*r+int(np.max(abs(lo)))<2**63
    return hi*r+lo
def op(A,scale):return F(norm_bound(A),scale)
def qnorm(A,scale):
    g=split(A.T,A) if A.shape[0]>=A.shape[1] else split(A,A.T)
    return min(op(A,scale),F(root(norm_bound(g)),scale))
def sym(A):
    assert 2*int(np.max(abs(A)))<2**63
    return (A+A.T)//2
base=np.load('az_base.npz');nv=F(str(base['nv']));eta=F(str(base['eta']));M=base['M'];del base
carr=np.load('az_carr.npy')
H=np.load('az_H.npy',mmap_mode='r');CT=np.load('az_C.npy',mmap_mode='r');V=np.load('az_V.npy',mmap_mode='r');n,m=CT.shape;r=len(carr)
assert (n,m,r)==(12619,5080,960) and H.shape==(n,n) and V.shape==(n,m)
eh=F(Path('az_H.err').read_text());rho=F(Path('az_C.err').read_text())
low=np.load('aw_low_bounds.npz')['d'];pl=np.arange(2,1024,2,dtype=np.int64);j=np.r_[pl[2*low[pl]<W],z['j0']];k=np.r_[pl[2*low[pl]>W],a['j0']]
assert len(j)==m and len(k)==n and np.array_equal(carr,np.load('az_carr.npy'))
f=np.load('az_cross_F.npz');assert np.array_equal(f['ids'],j);Fm=f['mat'];ef=F(root(int(f['row'].max())*int(f['col'])),SA)
G=np.empty((r,n),np.int64);rs=np.zeros(r,np.int64);cc=0
for i in range(4):
    l=i*n//4;h=(i+1)*n//4;f=np.load(f'az_cross_G{i}.npz');assert np.array_equal(f['ids'],k[l:h]);G[:,l:h]=f['mat'];rs+=f['row'];cc=max(cc,int(f['col']))
eg=F(root(int(rs.max())*cc),SA)
print('BA inputs',n,m,r,'ef',ef,'eg',eg,'eh',eh,'rho',rho,flush=True)
t=time.monotonic();hf=np.empty((n,n),dtype=np.float64,order='F')
for l in range(0,n,256):hf[l:l+256]=H[l:l+256]/S
cf=cho_factor(hf,lower=True,overwrite_a=True,check_finite=False)
Yf=cho_solve(cf,G.T.astype(float)/SA,check_finite=False);Yround=np.rint(Yf*U);assert np.all(np.isfinite(Yround)) and np.max(np.abs(Yround))<2**40
Y=Yround.astype(np.int64)
print('R56G_CAST Y int64 abs',max(-int(Y.min()),int(Y.max())),flush=True)
del Yround,cf,hf,Yf;gc.collect()
ny=qnorm(Y,U);print('BA Y norm',ny,float(ny),'elapsed',time.monotonic()-t,flush=True)
E=np.empty((n,r),np.int64)
for l in range(0,n,256):
    x=H[l:l+256].astype(np.int64);E[l:l+len(x)]=split(x,Y)//U-2*G[:,l:l+len(x)].T
errE=eh*ny+eg+F(root(n*r),S);ne=op(E,S)+errE
print('BA Y residual',ne,float(ne),'grid',float(op(E,S)),'error',float(errE),flush=True)
np.savez('ba_solve_checkpoint.npz',Y=Y,E=E,ny=str(ny),ne=str(ne),errE=str(errE))
print('BA solve checkpoint PASS',flush=True)
