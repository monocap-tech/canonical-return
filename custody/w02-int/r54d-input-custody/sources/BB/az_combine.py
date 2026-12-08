"""Combine contiguous arithmetic cross enclosures and construct the trial input.
Run only after all six chunk certificates and the base certificate have passed.
"""
from pathlib import Path
exec(Path('au_exterior.py').read_text().split('counts=[]\nimport sys')[0])
S=2**26;U=2**21;SA=2**25;p=1
hj=z['j1'];hw=z['b1'];hk=a['j1'];ha=a['a1'];low=np.load('aw_low_bounds.npz')['d'];pl=np.arange(1,1024,2,dtype=np.int64)
lj=pl[2*low[pl]<W];lk=pl[2*low[pl]>W];j=np.r_[lj,hj];k=np.r_[lk,hk];m=len(j);n=len(k)
carr=np.load('az_carr.npy');assert len(carr)==640 and len(np.unique(carr))==640 and np.all(np.isin(carr,j))
b=np.load('az_base.npz');M=b['M'];eta=F(str(b['eta']));nv=F(str(b['nv']));vsq=int(b['vsq']);V=np.load('az_V.npy',mmap_mode='r')
assert (m,n)==(5143,12811) and V.shape==(n,m) and M.shape==(m,m)
def ceilroot(x):return isqrt(x)+(isqrt(x)**2<x)
def load(name,ids):
    f=np.load('az_cross_'+name+'.npz');assert np.array_equal(f['ids'],ids);x=f['mat'];rs=f['row'];cc=int(f['col']);assert x.shape==(len(carr),len(ids)) and rs.shape==(len(carr),) and np.all(rs>=0) and cc>=0
    return x,rs,cc
Fmat,rs,cc=load('F',j);ef=F(ceilroot(int(rs.max())*cc),SA)
Gmat=np.empty((len(carr),n),dtype=np.int64);rs=np.zeros(len(carr),dtype=np.int64);cc=0
for i in range(4):
    l=i*n//4;h=(i+1)*n//4;x,r,c=load('G'+str(i),k[l:h]);Gmat[:,l:h]=x;rs+=r;cc=max(cc,c)
eg=F(ceilroot(int(rs.max())*cc),SA)
assert square_bound(Gmat,1)*vsq<2**106
Gf=Gmat.astype(float);Lmat=Fmat.copy()
for l in range(0,m,256):
    GV=Gf@V[:,l:l+256].astype(float)
    assert np.all(abs(GV)<2**53) and np.all(GV==GV.astype(np.int64));Lmat[:,l:l+GV.shape[1]]-=GV.astype(np.int64)//U
el=ef+eg*nv+F(ceilroot(Lmat.size),SA)
Dmat,rs,cc=load('D',carr);ed=F(ceilroot(int(rs.max())*cc),SA)+F(len(carr),SA);Dmat=(Dmat+Dmat.T)//2
np.savez('ay_metric_input_1.npz',M=M,eta=str(eta),Lmat=Lmat,el=str(el),Dmat=Dmat,ed=str(ed),carr=carr)
print('AZ metric input enclosed', 'ef',ef,'eg',eg,'el',el,'ed',ed,'eta',eta,flush=True)
