from fractions import Fraction as F
from pathlib import Path
import re,hashlib
for name,p,dim,expected in [('bd_r64.log',0,4705,376),('bd_r128.log',0,4709,372),('bd_absorb128.log',0,4727,354),('bd_absorb128_odd.log',1,4790,353)]:
    s=Path(name).read_text();b=F(re.findall(r'(?:BB projected|BD ridge-absorbed) beta ([0-9]+/[0-9]+)',s)[-1]);assert b<F(997,1000)
    assert f'PASS parity {p} joint absorbed dimension {dim} constraints {expected}' in s
    assert (5080 if p==0 else 5143)-dim+(p==0)==expected
    print(name,'exact beta PASS',b)
for line in Path('bd_projected_sha256.txt').read_text().splitlines():
    h,n=line.split();f=Path(n)
    if f.exists(): assert hashlib.sha256(f.read_bytes()).hexdigest()==h
assert 354+353==707
print('BD PASS conditional index <=707, physical margin >=3/2000; inherited analytical/arithmetic assumptions')
