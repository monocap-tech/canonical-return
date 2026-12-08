from pathlib import Path
from fractions import Fraction as F
import re
for name,d,k,pattern in [('ba_ridge16',4551,592,r'BA beta (\d+/\d+)'),('ba_projected16',4555,588,r'BA projected beta (\d+/\d+)'),('ba_projected32',4562,581,r'BA projected beta (\d+/\d+)'),('ba_projected64',4563,580,r'BA projected beta (\d+/\d+)')]:
    s=Path(name+'.log').read_text();assert Path(name+'.exit').read_text().strip()=='0'
    b=F(re.search(pattern,s)[1]);assert b<F(997,1000)
    assert tuple(map(int,re.search(r'BA PASS parity 1 joint absorbed dimension (\d+) constraints (\d+)',s).groups()))==(d,k) and d+k==5143
    print(name,'PASS',b,k)
for name in ('ba_solve','ba_metric'):assert Path(name+'.exit').read_text().strip()=='0'
assert 608+580==1188 and 1202-1188==14
print('BA PASS conditional combined index <=1188; inherited even 608, newly certified odd 580')
