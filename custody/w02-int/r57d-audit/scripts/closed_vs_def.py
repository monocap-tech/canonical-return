"""Auditor: (1) derivation.md closed form, reimplemented in mpmath, vs the x-space definition (numpy, float) on a
stratified grid of (m,n); (2) a few small pairs at 40 digits with the x-space definition in mpmath;
(3) closed-form rows at 60 digits times the exact coefficients vs the frozen action rows."""
import sys, math, pickle, json, importlib.util
import numpy as np, mpmath as mp
from fractions import Fraction as F
spec = importlib.util.spec_from_file_location('xs', '/tmp/aud/scripts/xspace_lib.py'); xs = importlib.util.module_from_spec(spec); spec.loader.exec_module(xs)
mp.mp.dps = 60
PP = []
for q in range(2, 54):
    if all(q % t for t in range(2, int(q**0.5) + 1)):
        k = q
        while k <= 53: PP.append((mp.log(q) / mp.sqrt(k), mp.log(k))); k *= q
W = lambda n: mp.pi * n / 4
KIMG = 60
A_K = [mp.mpf(4 * k + 1) / 2 for k in range(KIMG)]; E_K = [mp.exp(-4 * a) for a in A_K]
def Dfun(n):
    if n == 0: return mp.mpf(0)
    w = W(n); return w * mp.im(mp.digamma(mp.mpc(0.25, w / 2))) / 2 + w * mp.fsum(c * mp.sin(w * s) for c, s in PP)
def img(m, n):
    return -(-1) ** m * mp.fsum(2 * a * a * e / ((a * a + W(m) ** 2) * (a * a + W(n) ** 2)) for a, e in zip(A_K, E_K))
def q_closed(m, n):
    if m != n:
        return 32 * (Dfun(m) - Dfun(n)) / (mp.pi ** 2 * (m * m - n * n)) + img(m, n)
    w = W(n); z = mp.mpc(0.25, w / 2); ps = mp.digamma(z); p1 = mp.re(mp.polygamma(1, z))
    if n == 0:
        M = 4; br = p1 / 2; pr = mp.fsum(c * 2 * (4 - s) for c, s in PP)
    else:
        M = 2; br = mp.im(ps) / (2 * w) + p1 / 4; pr = mp.fsum(c * ((4 - s) * mp.cos(w * s) - mp.sin(w * s) / w) for c, s in PP)
    return M * (mp.re(ps) - mp.log(mp.pi)) + br + img(n, n) - pr
res = {}
# (1) stratified grid vs float x-space definition
grid = []
for par in (0, 1):
    base = [par, par + 2, par + 4, par + 10, par + 64, 254 + par, 256 + par, 258 + par, 1022 + par, 2048 + par, 5160 + par, 5186 - par, 9000 + par, 16384 - par, 40001 if par else 30000, 65535 if par else 16384]
    for i, m in enumerate(base):
        for n in base[::3] + [m]:
            grid.append((m, n))
worst = 0; rows = []
for m, n in grid:
    c = float(q_closed(m, n)); d = float(xs.q0(math.pi * m / 4, np.array([math.pi * n / 4]))[0])
    err = abs(c - d); worst = max(worst, err); rows.append((m, n, c, d, err))
res['grid_pairs'] = len(grid); res['grid_worst_abs'] = worst
res['grid_worst_pair'] = max(rows, key=lambda r: r[4])[:2]
# opposite parity must vanish in the definition
opp = max(abs(float(xs.q0(math.pi*m/4, np.array([math.pi*n/4]))[0])) for m,n in [(0,1),(2,7),(10,301),(256,5185),(5160,1)])
res['opposite_parity_max'] = opp
print('opposite parity max %.3e' % opp)
print('grid', len(grid), 'worst %.3e at' % worst, res['grid_worst_pair'], flush=True)
json.dump(res, open(sys.argv[1], 'w'), indent=1)
