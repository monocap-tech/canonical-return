#!/usr/bin/env python3
"""Check the specific AV execution logs; not a substitute for running the audits."""
from pathlib import Path
from fractions import Fraction as F
import re, numpy as np
counts=[]
for tag,p,n,m in [('even',0,12560,4628),('odd',1,12751,4691)]:
 assert Path(f'av_{tag}.exit').read_text().strip()=='0'
 s=Path(f'av_{tag}.log').read_text()
 def get(pat):
  r=re.search(pat,s);assert r;return F(r.group(1))
 rho=get(r'rho (\d+/\d+)');eh=get(r'AV H constructed error (\d+/\d+)');nv=get(r'AV trial norm (\d+/\d+)');r0=get(r'AV exact grid residual (\d+/\d+)');beta=get(r'AV beta (\d+/\d+)')
 rr=r0+eh*nv+rho;gap=24*rr**2
 assert beta<F(997,1000) and rr < (F(2348,10**6) if p==0 else F(3514,10**6))
 assert gap < (F(1,7500) if p==0 else F(3,10000))
 match=re.search(rf'AV PASS parity {p} absorbed dimension (\d+) constraints (\d+)',s);assert match
 dim,c=map(int,match.groups());assert c==m-dim+512;counts.append(c)
 print(tag,'beta',beta,'residual',rr,'trial-inverse gap <',F(1,7500) if p==0 else F(3,10000),'constraints',c)
assert Path('av_low.exit').read_text().strip()=='0'
assert 'positive baseline modes [59, 60] remaining low exclusions [453, 452]' in Path('av_low.log').read_text()
z=np.load('av_low_release.npz');released=[]
for p in (0,1):
 j=z[f'j{p}'];assert np.all(j>=0) and np.all(j<1024) and np.all(j%2==p) and len(np.unique(j))==len(j);released.append(len(j))
assert counts==[1008,1018] and released==[59,60]
assert sum(counts)==2026 and sum(counts)-sum(released)==1907
print('AV PASS: retained inverse count',sum(counts),'released low coordinates',released,'conditional total',sum(counts)-sum(released))
