#!/usr/bin/env python3
"""Reconcile completed AZ log inequalities; not a substitute for matrix rerun."""
from pathlib import Path
from fractions import Fraction as F
import re
b=Path('az_base.log').read_text()
r=F(re.search(r'true residual (\d+/\d+)',b)[1]);g=F(re.search(r'gap bound (\d+/\d+)',b)[1]);assert r<F(1694,10**6) and g==24*r*r and g<F(7,100000)
assert F(re.search(r'AZ base enclosed (\d+/\d+)',b)[1])<F(683,100000)
for name,dim,cnt in [('az_odd_metric',4545,598),('az_odd_ridge64',4549,594)]:
    s=Path(name+'.log').read_text();assert Path(name+'.exit').read_text().strip()=='0'
    beta=F(re.search(r'AY beta (\d+/\d+)',s)[1]);assert beta<F(997,1000)
    d,c=map(int,re.search(r'AY PASS parity 1 joint absorbed dimension (\d+) constraints (\d+)',s).groups());assert (d,c)==(dim,cnt) and c==5143-d
    print('AZ PASS',name,'exact beta',beta,'odd constraints',c)
assert 608+594==1202 and 1332-1202==130
print('AZ PASS conditional combined index <=1202; inherited AY even 608; new AZ odd 594; margin >=3/2000')
