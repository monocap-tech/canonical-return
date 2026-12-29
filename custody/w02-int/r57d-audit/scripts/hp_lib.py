import mpmath as mp, importlib.util
spec = importlib.util.spec_from_file_location('cv', '/tmp/aud/scripts/closed_vs_def_lib.py'); cv = importlib.util.module_from_spec(spec); spec.loader.exec_module(cv)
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
