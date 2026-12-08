#!/usr/bin/env python3
"""Exact check of the two executed AS certificates (not a substitute for rerunning them)."""
from fractions import Fraction as F
from pathlib import Path
import re
counts=[]
for p,name,m in [(0,'whiten.log',4628),(1,'whiten_odd.log',4691)]:
    s=Path(name).read_text().split(f'AS parity {p} surplus columns')[1].split('AS parity')[0]
    beta=F(re.search(r'certified beta (\d+/\d+)',s)[1]);assert beta<F(499,500)
    k,c=map(int,re.search(r'absorbed dimension (\d+) constraints (\d+)',s).groups());assert c==m-k+512
    counts.append(c); print('AS exact logged beta check PASS',p,beta,'constraints',c)
assert counts==[1375,1380] and sum(counts)==2755 and F(1,2)*(1-F(499,500))==F(1,1000)
print('AS combined conditional negative-index upper bound',sum(counts),'physical margin >=1/1000')
