import sys, io, zipfile, hashlib, json, importlib.util
from pathlib import Path
import numpy as np, mpmath as mp
spec = importlib.util.spec_from_file_location('hp', '/tmp/aud/scripts/hp_lib.py'); hp = importlib.util.module_from_spec(spec); spec.loader.exec_module(hp)
root = Path('/home/claude/canonical-return'); parts = root / 'custody/T1D-archives/parts'
raw = b''.join(q.read_bytes() for q in sorted((parts / 'CR-INT-T1D-BN-reproducibility.zip').glob('part-*.bin')))
assert hashlib.sha256(raw).hexdigest() == 'bbacffd4300d895415b7506d69bd51cbc8437e6017b2851e2f62879ee35b3d5a'
z = zipfile.ZipFile(io.BytesIO(raw)); out = []
for par in ('even', 'odd'):
    p = int(par == 'odd')
    f = np.load(io.BytesIO(z.read(f'cr_int_t1d_bn/{par}_extension_energy.npz')), allow_pickle=False)
    D = int(str(f['scale'])); idx = [int(x) for x in f['indices']]
    mp.mp.dps = 50
    W = lambda n: mp.pi * n / 4
    rr = lambda n: (mp.mpf(1) / 4 + W(p) ** 2) / (mp.mpf(1) / 4 + W(n) ** 2)
    for i, j in [(0, 0), (1, 0), (3, 2), (5, 5)]:
        ni, nj = idx[i], idx[j]
        q = lambda a, b: hp.q0def(a, b)
        v = q(ni, nj) - rr(ni) * q(p, nj) - rr(nj) * q(ni, p) + rr(ni) * rr(nj) * q(p, p)
        lo = mp.mpf(int(f['lo'][i][j])) / D; hi = mp.mpf(int(f['hi'][i][j])) / D; c = (lo + hi) / 2
        out.append((par, ni, nj, mp.nstr(v, 25), float(abs(v - c)), float(hi - lo)))
        print(par, ni, nj, mp.nstr(v, 20), 'dist to interval centre %.2e' % float(abs(v - c)), flush=True)
json.dump(out, open('/tmp/aud/bn_hp.json', 'w'))
