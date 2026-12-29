"""Auditor: independent float64 census of d_j for every label 1024 <= j < 56e6 (asymptotic digamma, no Arb),
checking that every label with d_j <= t + 1e-6 is a listed AQ/AS label, and reporting the unlisted minimum."""
import io, zipfile, hashlib, json, math
from pathlib import Path
import numpy as np, mpmath as mp
root = Path('/home/claude/canonical-return'); parts = root / 'custody/T1D-archives/parts'
raw = b''.join(q.read_bytes() for q in sorted((parts / 'CR-INT-T1D-BD-reproducibility.zip').glob('part-*.bin')))
assert hashlib.sha256(raw).hexdigest() == '0fdff945137c129a2b6ef3d57881c56a6d87ba2ceaab45165d33c8dadb16b1e3'
z = zipfile.ZipFile(io.BytesIO(raw))
aq = np.load(io.BytesIO(z.read('aq_deficits.npz'))); as_ = np.load(io.BytesIO(z.read('as_surplus.npz')))
N = 56_000_000; listed = np.zeros(N, bool); deficit = np.zeros(N, bool)
for par in (0, 1):
    listed[aq[f'j{par}']] = True; listed[as_[f'j{par}']] = True; deficit[aq[f'j{par}']] = True
pp = []
for q in range(2, 54):
    if all(q % t for t in range(2, int(q**.5) + 1)):
        k = q
        while k <= 53: pp.append((k, q)); k *= q
kap = np.array([math.log(q) / math.sqrt(n) for n, q in pp]); th = np.array([math.pi * math.log(n) / 8 for n, _ in pp])
B = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6]
def repsi(y):
    zz = 0.25 + 1j * y
    s = np.log(zz) - 1 / (2 * zz)
    zp = zz * zz; acc = zp
    for k, b in enumerate(B, 1):
        s -= b / (2 * k * acc); acc = acc * zp
    return s.real
# validate the asymptotic against mpmath at a few points
for j in (1024, 1025, 70795, 10**6 + 1, N - 1):
    y = math.pi * j / 16
    assert abs(repsi(np.array([y]))[0] - float(mp.re(mp.digamma(mp.mpc(0.25, y))))) < 1e-13
t = 0.5; LOGPI = math.log(math.pi); lam = 399 / 50
bad_unlisted = 0; low_listed_def = 0; minv = (9e9, None); step = 2_000_000
for s in range(1024, N, step):
    j = np.arange(s, min(N, s + step), dtype=np.int64)
    a = 2 * (kap[None, :] * np.cos(np.outer(j.astype(float), th))).sum(1)
    d = repsi(math.pi * j / 16) - LOGPI - 0.4 * a - 0.6 * lam
    low = d <= t + 1e-6
    bad_unlisted += int(np.sum(low & ~listed[j]))
    um = ~listed[j]
    if um.any():
        i = np.argmin(np.where(um, d, 9e9))
        if d[i] - t < minv[0]: minv = (float(d[i] - t), int(j[i]))
    low_listed_def += int(np.sum(low & deficit[j]))
# beyond N, float check of the same bound
yb = math.pi * N / 16
beyond = float(mp.re(mp.digamma(mp.mpc(0.25, yb)))) - LOGPI - 0.4 * 2 * kap.sum() - 0.6 * lam
res = {'labels': N - 1024, 'labels_with_d_le_t_not_listed': bad_unlisted, 'unlisted_min_d_minus_t': minv[0], 'at_j': minv[1],
       'deficit_labels_with_d_le_t': low_listed_def, 'deficit_labels_total': int(deficit.sum()), 'beyond_N_bound': beyond}
print(json.dumps(res)); json.dump(res, open('/tmp/aud/census_float.json', 'w'))
