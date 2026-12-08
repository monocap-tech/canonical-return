#!/usr/bin/env python3
"""Check executed AY even and inherited AX odd log claims; not a matrix rerun."""
from pathlib import Path
from fractions import Fraction as F
import re
s=Path('ay_refined_even.log').read_text()
assert Path('ay_refined_even.exit').read_text().strip()=='0'
def frac(pattern,log=s):
    m=re.search(pattern,log);assert m;return F(m[1])
rho=frac(r'rho (\d+/\d+)');eh=frac(r'H constructed error (\d+/\d+)');nv=frac(r'trial norm (\d+/\d+)');r0=frac(r'exact grid residual (\d+/\d+)')
rr=r0+eh*nv+rho
assert rr<F(1731,10**6) and 24*rr**2<F(1,13000)
beta=frac(r'AY beta (\d+/\d+)');assert beta<F(997,1000)
m=re.search(r'AY PASS parity 0 joint absorbed dimension (\d+) constraints (\d+)',s);assert m
n,c=map(int,m.groups());assert (n,c)==(4473,608) and c==5080-n+1
odd=Path('full_o997_20_.98.log').read_text(); b=frac(r'beta (\d+/\d+)',odd);g=frac(r'gamma (\d+/\d+)',odd);t=F(997,1000);h=F(992,1000)
assert b<t and g*g<(t-b)*(t-h)
assert 'AX PASS parity 1 absorbed new low dimensions 234 remaining constraints 724' in odd
assert c+724==1332 and 1443-1332==111
print('AY PASS log reconciliation: even residual',rr,'gap <1/13000; even beta',beta)
print('AY even 608; inherited AX odd 724; conditional index <=1332; margin >=3/2000')
