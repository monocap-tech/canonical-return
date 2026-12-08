"""Checkpointed AX arithmetic factors for AZ. Each chunk has its own exact
row/column error sums, which are combined before any spectral certificate.
"""
from pathlib import Path
import os
exec(Path('au_exterior.py').read_text().split('counts=[]\nimport sys')[0])
from time import monotonic
from functools import lru_cache
import sys
p=1;S=2**26;hj=z['j1'];hw=z['b1'];hk=a['j1'];ha=a['a1'];low=np.load('aw_low_bounds.npz')['d'];pl=np.arange(1,1024,2,dtype=np.int64)
lj=pl[2*low[pl]<W];lw=W-2*low[lj];lk=pl[2*low[pl]>W];la=np.array([(int(2*low[i])-W)*W//int(2*low[i]) for i in lk],dtype=np.int64)
j=np.r_[lj,hj];w=np.r_[lw,hw];k=np.r_[lk,hk];al=np.r_[la,ha];m=len(j);n=len(k)
assert (m,n)==(5143,12811)
import ax_arithmetic as ar
ar.p.logn=lru_cache(None)(ar.p.logn)
t=monotonic()
mode=sys.argv[1]
if mode=='select':
    M=np.load('az_base.npz')['M'];_,near=eigh(M.astype(float)/S,subset_by_value=(.94,1.60),check_finite=False)
    lev=np.sum(near*near,axis=1);del near,M
    carr=np.sort(np.r_[hj[np.argsort(lev[len(lj):])[-512:]],lj[np.argsort(lev[:len(lj)])[-128:]]]);assert len(np.unique(carr))==640
    np.save('az_carr.npy',carr);print('AZ selected',len(carr),'elapsed',monotonic()-t,flush=True)
    ar.prepare(np.concatenate([carr,j,k]));np.savez('az_phases.npz',ids=ar.CACHED_IDS,**{f'{q}_{v}':a for q,cs in ar.PHASE_CACHE.items() for v,a in zip(('c','s'),cs)})
    print('AZ rational phase tables ready',monotonic()-t,flush=True)
else:
    carr=np.load('bi_new.npy');ph=np.load('az_phases.npz');ar.CACHED_IDS=ph['ids'];ar.PHASE_CACHE={q:(ph[f'{q}_c'],ph[f'{q}_s']) for q in ar.p.pp};assert np.array_equal(ar.CACHED_IDS,np.union1d(j,k));assert len(carr)==64
    if mode=='F':ids,weights=j,w
    elif mode=='D':ids,weights=carr,np.full(len(carr),W,dtype=np.int64)
    else:
        i=int(mode[1:]);assert mode[0]=='G' and 0<=i<4;lo=i*n//4;hi=(i+1)*n//4;ids,weights=k[lo:hi],al[lo:hi]
    out=np.empty((len(carr),len(ids)),dtype=np.int64);rs=np.zeros(len(carr),dtype=np.int64);cc=0
    for l in range(0,len(ids),256):
        x,r,c=ar.slack_cross(carr,np.full(len(carr),W,dtype=np.int64),ids[l:l+256],p,weights[l:l+256]);out[:,l:l+x.shape[1]]=x;rs+=r;cc=max(cc,int(c.max()))
    old=np.load(Path(os.environ.get('BI_PARENT','/mnt/data/cr_int_t1d_bg'))/('az_cross_'+mode+'.npz'));assert np.array_equal(old['ids'],ids);np.savez(f'az_cross_{mode}.npz',mat=np.vstack([old['mat'],out]),row=np.r_[old['row'],rs],col=int(old['col'])+cc,ids=ids)
    print('AZ',mode,'enclosed','row',int(rs.max()),'col',cc,'elapsed',monotonic()-t,flush=True)
