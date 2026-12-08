#!/usr/bin/env python3
"""AS: directed lower bounds on positive surplus at selected circle frequencies.
Imports AQ scan seed/table certification; does not alter AQ deficits.
"""
from pathlib import Path
s=Path('aq_scan.py').read_text(); exec(s[:s.index('# t=1/2. Exact upper normalized deficit')])
z=np.load('aq_deficits.npz'); W=10**8
out={}
for par in (0,1):
    j=z[f'j{par}']; v=np.unique(np.concatenate([j+i for i in (-6,-2,2,6)]))
    v=v[(v>=1024)&(v<N)]; assert np.all(v%2==par)
    low=v%R;high=v//R; val=np.zeros(len(v),dtype=np.int64)
    for w,(cl,sl,ch,sh) in zip(weights,tables):
        c=(cl[low]*ch[high]-sl[low]*sh[high])//D
        val+=(w*c)//D
    a=val+slack
    gam=np.empty_like(v)
    for k in range(10,N.bit_length()):
        lo=1<<k; mask=(v>=lo)&(v<2*lo)
        gam[mask]=k*l2+logtab[((v[mask]-lo)*1024)//lo]+cgrid
    num=5*gam-2*a-int(3*F(399,50)*D)
    mask=num>5*D//2
    v=v[mask];num=num[mask]
    alpha=np.array([(int(x)-5*D//2)*W//int(x) for x in num],dtype=np.int64)
    assert np.all(alpha>=0)&np.all(alpha<W)
    assert not np.intersect1d(v,j).size
    keep=alpha>0;out[f'j{par}']=v[keep];out[f'a{par}']=alpha[keep]
    print('AS certified surplus frequencies',par,len(v[keep]),'alpha min/max',alpha[keep].min(),alpha[keep].max(),flush=True)
np.savez('as_surplus.npz',**out)
