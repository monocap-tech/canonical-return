"""AZ full odd arithmetic-metric trial. Inherited AX signed translations,
with checkpointed AZ surplus trial and tighter norm enclosure.
"""
from pathlib import Path
exec(Path('au_exterior.py').read_text().split('counts=[]\nimport sys')[0])
from time import monotonic
from functools import lru_cache
import os
S=2**26;U=2**21;p=1
hj=z['j1'];hw=z['b1'];hk=a['j1'];ha=a['a1'];low=np.load('aw_low_bounds.npz')['d'];pl=np.arange(1,1024,2,dtype=np.int64)
lj=pl[2*low[pl]<W];lw=W-2*low[lj];lk=pl[2*low[pl]>W];la=np.array([(int(2*low[i])-W)*W//int(2*low[i]) for i in lk],dtype=np.int64)
j=np.r_[lj,hj];w=np.r_[lw,hw];k=np.r_[lk,hk];al=np.r_[la,ha];m=len(j);n=len(k)
assert m==5143 and n==12811
b=np.load('az_base.npz');M=b['M'];eta=F(str(b['eta']));nv=F(str(b['nv']));vsq=int(b['vsq']);V=np.load('az_V.npy',mmap_mode='r')
assert V.shape==(n,m) and M.shape==(m,m)
import ax_arithmetic as ar
assert F(399,100)<4 and 4<F(24,5)
ar.p.logn=lru_cache(None)(ar.p.logn)
count=int(os.environ.get('AZ_HIGH','512'));nlow=int(os.environ.get('AZ_LOW','128'));t=monotonic()
_,near=eigh(M.astype(float)/S,subset_by_value=(.94,1.60),check_finite=False)
lev=np.sum(near*near,axis=1);del near
carr=np.sort(np.r_[hj[np.argsort(lev[len(lj):])[-count:]],lj[np.argsort(lev[:len(lj)])[-nlow:]]]);assert len(np.unique(carr))==count+nlow
print('AZ carriers',len(carr),'elapsed',monotonic()-t,flush=True)
ar.prepare(np.concatenate([carr,j,k]));SA=ar.SAX;assert SA==2**25

def rcross(ids,weights):
    out=np.empty((len(carr),len(ids)),dtype=np.int64);rs=np.zeros(len(carr),dtype=np.int64);cc=0
    for l in range(0,len(ids),256):
        x,r,c=ar.slack_cross(carr,np.full(len(carr),W,dtype=np.int64),ids[l:l+256],p,weights[l:l+256]);out[:,l:l+x.shape[1]]=x;rs+=r;cc=max(cc,int(c.max()))
    e=int(rs.max())*cc;return out,F(isqrt(e)+(isqrt(e)**2<e),SA)
Fmat,ef=rcross(j,w);print('AZ F enclosed',ef,'elapsed',monotonic()-t,flush=True)
Gmat,eg=rcross(k,al);print('AZ G enclosed',eg,'elapsed',monotonic()-t,flush=True)
assert square_bound(Gmat,1)*vsq<2**106
Lmat=Fmat.copy()
for l in range(0,m,256):
    GV=Gmat.astype(float)@V[:,l:l+256].astype(float)
    assert np.all(abs(GV)<2**53) and np.all(GV==GV.astype(np.int64));Lmat[:,l:l+GV.shape[1]]-=GV.astype(np.int64)//U
el=ef+eg*nv+F(isqrt(Lmat.size)+(isqrt(Lmat.size)**2<Lmat.size),SA)
Dmat,ed=rcross(carr,np.full(len(carr),W,dtype=np.int64));Dmat=(Dmat+Dmat.T)//2;ed+=F(len(carr),SA)
np.savez('ay_metric_input_1.npz',M=M,eta=str(eta),Lmat=Lmat,el=str(el),Dmat=Dmat,ed=str(ed),carr=carr)
print('AZ metric input enclosed',el,ed,'elapsed',monotonic()-t,flush=True)
