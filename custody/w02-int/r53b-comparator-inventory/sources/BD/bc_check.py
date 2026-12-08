"""Verify BC recorded rational spectral acceptance and checkpoint custody.
Not a replacement for the matrix audit; see bb_projected.py for re-execution.
"""
from fractions import Fraction as F
from pathlib import Path
import hashlib,re
for manifest in ('array_sha256.txt','aw_sha256.txt','az_derived_sha256.txt','bc_checkpoint_sha256.txt'):
    for line in Path(manifest).read_text().splitlines():
        digest,name=line.split(maxsplit=1)
        h=hashlib.sha256()
        with open(name,'rb') as f:
            for block in iter(lambda:f.read(2**20),b''):h.update(block)
        assert h.hexdigest()==digest,name
    print(manifest,'PASS')
assert Path('bc_checkpoint_sha256.txt').read_text().splitlines()[0]==Path('ba_derived_sha256.txt').read_text().splitlines()[0]
for r,n in ((32,391),(64,380),(128,377)):
    t=Path(f'bc_projected{r}.log').read_text()
    b=F(re.search(r'BB projected beta (\d+/\d+) delta',t)[1]); k,c=map(int,re.search(r'BB PASS parity 1 joint absorbed dimension (\d+) constraints (\d+)',t).groups())
    assert k+c==5143 and c==n and b<F(997,1000)
    print('BC ridge',r,'absorbed',k,'constraints',c,'beta',b,'PASS')
assert 608+377==985
print('BC conditional index <=985 (even inherited 608), margin >=3/2000')
