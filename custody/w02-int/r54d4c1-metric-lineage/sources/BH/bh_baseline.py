"""Stratified matched-size leverage proposal; principal restriction of enclosed checkpoint."""
import numpy as np
f=np.load('bb_metric_input.npz');Q=np.load('bh_near.npy');z=np.load('aq_deficits.npz');low=np.load('aw_low_bounds.npz')['d'];p=np.arange(2,1024,2);j=np.r_[p[2*low[p]<10**8],z['j0']];assert len(j)==len(Q);ids=f['carr'][832:];pos={x:i for i,x in enumerate(j)};scores=np.sum(Q[[pos[x] for x in ids]]**2,axis=1);sel=[]
for mask,k in [(ids<1024,12),(ids>=1024,20)]:
 ii=np.flatnonzero(mask);sel.extend(ii[np.argsort(scores[ii])[-k:]])
idx=np.r_[np.arange(832),832+np.array(sel)];out={k:f[k] for k in f.files};out['Dmat']=out['Dmat'][np.ix_(idx,idx)];out['Lmat']=out['Lmat'][idx];out['carr']=out['carr'][idx];np.savez('bh_leverage_input.npz',**out);np.save('bh_leverage_ids.npy',ids[sel]);print('leverage baseline selected',ids[sel])
