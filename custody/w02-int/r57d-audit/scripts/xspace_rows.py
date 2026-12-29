"""Auditor's independent check of CR-INT finite-head rows from the DEFINITION of the Weil line form,
in x-space (Gauss integral for digamma), sharing no formula with derivation.md or bq_action.py.
q0(f,g) = (1/2pi) int (Re psi(1/4+ir/2) - log pi) f^ conj g^ dr - sum_{k<=53} Lambda(k)/sqrt k [k_fg(log k)+k_fg(-log k)],
with k_fg(t) = int f(y+t) g(y) dy and, by psi(s) = int_0^inf (e^-u/u - e^{-su}/(1-e^-u)) du,
(1/2pi) int Re psi(1/4+ir/2) f^ conj g^ dr = int_0^inf [k(0) e^-u/u - e^{-u/4} K(u/2)/(1-e^-u)] du, K(t)=(k(t)+k(-t))/2.
Usage: python xspace_rows.py INPUTS.pkl even|odd m1,m2,...  -> compares row m of the frozen action with A_row(m) @ C / CS."""
import sys, pickle, math, json
import numpy as np
from fractions import Fraction as F
import mpmath
inp = pickle.load(open(sys.argv[1], 'rb')); par = sys.argv[2]; P = int(par == 'odd')
rows = [int(x) for x in sys.argv[3].split(',')]
Y, ms, ids, C, CS = inp['Y'], inp['ms'], inp['ids'], inp['C'], inp['CS']
row_of = {int(m): i for i, m in enumerate(ms)}
Cf = np.array([[float(F(int(v), CS)) for v in r] for r in C])  # coefficients as floats (exact ints / CS)
w = lambda n: math.pi * n / 4
PP = []
for q in range(2, 54):
    if all(q % t for t in range(2, int(q**0.5) + 1)):
        k = q
        while k <= 53: PP.append((k, math.log(q) / math.sqrt(k), math.log(k))); k *= q
assert len(PP) == 24
E1_8 = float(mpmath.e1(8)); LOGPI = math.log(math.pi)
def S(c, phi, lo, hi):
    c = np.asarray(c, float)
    out = np.where(np.abs(c) < 1e-300, (hi - lo) * np.cos(phi), 0.0)
    cc = np.where(np.abs(c) < 1e-300, 1.0, c)
    return np.where(np.abs(c) < 1e-300, out, (np.sin(cc * hi + phi) - np.sin(cc * lo + phi)) / cc)
def kfun(t, a, b):  # f = cos(a y), g = cos(b y) on [0,4]; t array broadcast with a,b
    lo = np.maximum(0.0, -t); hi = np.minimum(4.0, 4.0 - t)
    return 0.5 * (S(a + b, a * t, lo, hi) + S(a - b, a * t, lo, hi))
gx, gw = np.polynomial.legendre.leggauss(24)
def q0(a, b):  # vectorized over b (array), a scalar
    b = np.asarray(b, float)
    k0 = kfun(np.zeros(1)[:, None], a, b[None, :])[0]
    fmax = (a + np.max(b)) / 2
    npieces = int(8 * fmax / (2 * math.pi) * 2) + 64
    # graded near 0: first piece split geometrically
    edges = np.concatenate([[0.0], np.geomspace(1e-6, 8.0 / npieces, 20), np.linspace(8.0 / npieces, 8.0, npieces)[1:]])
    tot = np.zeros(len(b))
    for i0 in range(0, len(edges) - 1, 4096):
        e = edges[i0:i0 + 4097]; L = e[:-1]; R = e[1:]
        u = ((R - L)[:, None] * (gx[None, :] + 1) / 2 + L[:, None]).ravel(); wt = ((R - L)[:, None] * gw[None, :] / 2).ravel()
        for j0 in range(0, len(b), 16):
            bb = b[j0:j0 + 16]
            K = 0.5 * (kfun(u[:, None] / 2, a, bb[None, :]) + kfun(-u[:, None] / 2, a, bb[None, :]))
            integ = k0[None, j0:j0 + 16] * np.exp(-u)[:, None] / u[:, None] - np.exp(-u / 4)[:, None] * K / (-np.expm1(-u))[:, None]
            tot[j0:j0 + 16] += wt @ integ
    arch = tot + k0 * E1_8 - LOGPI * k0
    prime = sum(c * (kfun(np.array([s]), a, b) + kfun(np.array([-s]), a, b)) for _, c, s in PP)
    return arch - prime
ns = np.array([w(n) for n in ids]); wp = w(P)
rr = (0.25 + wp**2) / (0.25 + ns**2)
# pole-null check of the lifts: int_0^4 v(y) e^{+-(y-2)/2} dy = 0
yy = np.linspace(0, 4, 400001)
def pole(n, sgn):
    f = np.cos(w(n) * yy) * np.exp(sgn * (yy - 2) / 2); return np.trapezoid(f, yy)
pn = max(abs(pole(n, s) - r * pole(P, s)) for n, r in zip(ids[:20], rr[:20]) for s in (1, -1))
out = {'parity': par, 'pole_null_residual_first20': pn, 'rows': []}
for m in rows:
    Mm = 4 if m == 0 else 2
    vals = q0(w(m), np.concatenate([ns, [wp]]))
    Arow = (vals[:-1] - rr * vals[-1]) / math.sqrt(Mm)
    pred = Arow @ Cf
    fro = Y[row_of[m]].astype(float) / 1e12
    dev = np.abs(pred - fro)
    out['rows'].append({'m': m, 'max_abs_dev': float(dev.max()), 'max_abs_entry': float(np.abs(fro).max()), 'arow_max': float(np.abs(Arow).max())})
    print(par, m, 'maxdev %.3e' % dev.max(), 'max|Y| %.3e' % np.abs(fro).max(), flush=True)
print(json.dumps(out))
