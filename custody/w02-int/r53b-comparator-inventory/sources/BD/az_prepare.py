from pathlib import Path
exec(Path('au_exterior.py').read_text().split('counts=[]\nimport sys')[0])
import az_fast_gram as fast
from time import monotonic
import sys
S=2**26
p=0;hj=z['j0'];hw=z['b0'];hk=a['j0'];ha=a['a0'];low=np.load('aw_low_bounds.npz')['d'];pl=np.arange(2,1024,2,dtype=np.int64)
lj=pl[2*low[pl]<W];lw=W-2*low[lj];lk=pl[2*low[pl]>W];la=np.array([(int(2*low[i])-W)*W//int(2*low[i]) for i in lk],dtype=np.int64)
j=np.r_[lj,hj];w=np.r_[lw,hw];k=np.r_[lk,hk];al=np.r_[la,ha];m=len(j);n=len(k)
assert m==5080 and n==12619 and int(al.max())*24<23*W and int(w.max())<50*W
assert np.all(j[1:]>j[:-1])&np.all(k[1:]>k[:-1])&np.all(w>0)&np.all(al>0)
assert not np.intersect1d(j,k).size
r=fast.roots(w);s=fast.roots(al)
# Cross-check the specialized kernel against inherited exact-grid routines.
a0,e0=interval_matrix(j[:32],w[:32],0)
a1,e1=fast.checked_block(j[:32],j[:32],r[:32],r[:32]);assert np.array_equal(a0,a1) and e0==F(int(e1.sum(1).max()),S)
a0,er,ec=cross_interval(j[:32],w[:32],k[:64],al[:64],0)
a1,e1=fast.checked_block(j[:32],k[:64],r[:32],s[:64]);assert np.array_equal(a0,a1) and np.array_equal(er,e1.sum(1)) and ec==int(e1.sum(0).max())
print('AZ kernel comparison PASS',flush=True)
for label,xx,yy,rr,ss,diag in [('M',j,j,r,r,None),('C',k,j,s,r,None),('H',k,k,s,s,W-al)]:
    t=monotonic();N=len(xx);K=len(yy);out=np.lib.format.open_memmap('az_'+label+'.npy',mode='w+',dtype=np.int32,shape=(N,K));row=0;col=np.zeros(K,dtype=np.int64)
    for l in range(0,N,512):
        block,err=fast.checked_block(xx[l:l+512],yy,rr[l:l+512],ss,None if diag is None else diag[l:l+512]);out[l:l+len(block)]=block;row=max(row,int(err.sum(1,dtype=np.int64).max()));col+=err.sum(0,dtype=np.int64)
    out.flush()
    if label in ('M','H'):
        for l in range(0,N,256):assert np.array_equal(out[l:l+256],out[:,l:l+256].T)
        bound=F(row,S)
    else:
        er=row*int(col.max());bound=F(isqrt(er)+(isqrt(er)**2<er),S)
    Path('az_'+label+'.err').write_text(str(bound));print('AZ',label,'enclosed',bound,float(bound),'elapsed',monotonic()-t,flush=True);del out
