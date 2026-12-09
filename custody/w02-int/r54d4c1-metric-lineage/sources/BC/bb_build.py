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
old=np.load('ay_metric_input_1.npz');Dmat=old['Dmat'];ed=F(str(old['ed']));carr=old['carr'];del old
H=np.load('az_H.npy',mmap_mode='r');CT=np.load('az_C.npy',mmap_mode='r');V=np.load('az_V.npy',mmap_mode='r');n,m=CT.shape;r=len(carr)
assert (n,m,r)==(12811,5143,640) and H.shape==(n,n) and V.shape==(n,m)
eh=F(Path('az_H.err').read_text());rho=F(Path('az_C.err').read_text())
low=np.load('aw_low_bounds.npz')['d'];pl=np.arange(1,1024,2,dtype=np.int64);j=np.r_[pl[2*low[pl]<W],z['j1']];k=np.r_[pl[2*low[pl]>W],a['j1']]
assert len(j)==m and len(k)==n and np.array_equal(carr,np.load('az_carr.npy'))
f=np.load('az_cross_F.npz');assert np.array_equal(f['ids'],j);Fm=f['mat'];ef=F(root(int(f['row'].max())*int(f['col'])),SA)
G=np.empty((r,n),np.int64);rs=np.zeros(r,np.int64);cc=0
for i in range(4):
    l=i*n//4;h=(i+1)*n//4;f=np.load(f'az_cross_G{i}.npz');assert np.array_equal(f['ids'],k[l:h]);G[:,l:h]=f['mat'];rs+=f['row'];cc=max(cc,int(f['col']))
eg=F(root(int(rs.max())*cc),SA)
print('BA inputs',n,m,r,'ef',ef,'eg',eg,'eh',eh,'rho',rho,flush=True)
t=time.monotonic(); ck=np.load('ba_solve_checkpoint.npz');Y=ck['Y'];E=ck['E'];ny=F(str(ck['ny']));ne=F(str(ck['ne']));errE=F(str(ck['errE']));del ck
L=2*Fm.copy();del Fm
for l in range(0,m,256):
    v=V[:,l:l+256].astype(np.int64);ct=CT[:,l:l+256].astype(np.int64)
    L[:,l:l+v.shape[1]]-=split(Y.T,ct)//U
    L[:,l:l+v.shape[1]]+=split(E.T,v)//U
el=ef+ny*rho+errE*nv+2*F(root(r*m),S)
Q=sym(split(2*G,Y)//U)-sym(split(Y.T,E)//U)
eq=eg*ny+ny*errE+4*F(r,S)
# BB exact normalized carrier metric; bb_metric.py must have passed on the same carriers.
f=np.load('bb_metric_1.npz');assert np.array_equal(f['j'],carr)
lo,hi=f['Klo'],f['Khi'];den=int(f['scale']);assert lo.shape==hi.shape==(r,r) and np.all(lo<=hi)
assert max(int(np.max(abs(lo))),int(np.max(abs(hi))))*S<2**63
lo=lo*S//den;hi=-((-hi*S)//den)
K=(lo+hi)//2;err=np.maximum(K-lo,hi-K)
etaK=F(int(err.sum(1,dtype=np.int64).max()),S)
D=K-(8*Q)//35
assert np.array_equal(D,D.T)
ed2=etaK+c*eq+F(r,S)
print('BB joint effective metric errors','L',el,float(el),'D',ed2,float(ed2),'Q',eq,float(eq),flush=True)
np.savez('bb_metric_input.npz',M=M,eta=str(eta),Lmat=L,el=str(el),Dmat=D,ed=str(ed2),ny=str(ny),ne=str(ne),carr=carr)
print('BB metric checkpoint PASS elapsed',time.monotonic()-t,flush=True)
