import sys, math, pickle, json, importlib.util
import mpmath as mp
from fractions import Fraction as F
spec = importlib.util.spec_from_file_location('cv', '/tmp/aud/scripts/closed_vs_def_lib.py'); cv = importlib.util.module_from_spec(spec); spec.loader.exec_module(cv)
mode = sys.argv[1]
if mode == 'hp':
    mp.mp.dps = 45
    def k(t, a, b):
        lo = max(0, -t); hi = min(4, 4 - t)
        def S(c, ph):
            return (hi - lo) * mp.cos(ph) if c == 0 else (mp.sin(c * hi + ph) - mp.sin(c * lo + ph)) / c
        return (S(a + b, a * t) + S(a - b, a * t)) / 2
    def q0def(m, n):
        a = mp.pi * m / 4; b = mp.pi * n / 4; k0 = k(0, a, b)
        f = lambda u: k0 * mp.exp(-u) / u - mp.exp(-u / 4) * (k(u / 2, a, b) + k(-u / 2, a, b)) / 2 / (-mp.expm1(-u))
        arch = mp.quad(f, mp.linspace(0, 8, 33)) + k0 * mp.e1(8) - mp.log(mp.pi) * k0
        pr = mp.fsum(c * (k(s, a, b) + k(-s, a, b)) for c, s in cv.PP)
        return arch - pr
    out = []
    for m, n in [(0, 0), (0, 2), (2, 2), (2, 6), (8, 14), (1, 1), (1, 3), (3, 9), (7, 13)]:
        mp.mp.dps = 45; d = q0def(m, n); c = cv.q_closed(m, n)
        out.append((m, n, mp.nstr(d, 20), float(abs(d - c))))
        print(m, n, mp.nstr(d, 20), '%.2e' % float(abs(d - c)), flush=True)
    json.dump(out, open(sys.argv[2], 'w'))
else:
    par = mode; inp = pickle.load(open(sys.argv[2], 'rb')); rowsel = [int(x) for x in sys.argv[3].split(',')]
    Y, ms, ids, C, CS = inp['Y'], inp['ms'], inp['ids'], inp['C'], inp['CS']
    P = int(par == 'odd'); row_of = {int(m): i for i, m in enumerate(ms)}
    mp.mp.dps = 80
    rr = {n: (mp.mpf(1) / 4 + cv.W(P) ** 2) / (mp.mpf(1) / 4 + cv.W(n) ** 2) for n in ids}
    Dc = {}
    def D(n):
        if n not in Dc: Dc[n] = cv.Dfun(n)
        return Dc[n]
    Dg = {}
    def q(m, n):
        if m == n:
            if n not in Dg: Dg[n] = cv.q_closed(n, n)
            return Dg[n]
        return 32 * (D(m) - D(n)) / (mp.pi ** 2 * (m * m - n * n)) + cv.img(m, n)
    out = []
    for m in rowsel:
        sM = mp.sqrt(4 if m == 0 else 2); qp = q(m, P)
        A = [(q(m, n) - rr[n] * qp) / sM for n in ids]
        worst = 0
        for c in range(Y.shape[1]):
            v = mp.fsum(a * int(C[i, c]) for i, a in enumerate(A)) / CS
            dv = abs(v - mp.mpf(int(Y[row_of[m], c])) / 10**12)
            worst = max(worst, dv)
        out.append((m, float(worst))); print(par, m, 'max |closed*C - frozen| %.3e' % float(worst), flush=True)
    json.dump(out, open(sys.argv[4], 'w'))
