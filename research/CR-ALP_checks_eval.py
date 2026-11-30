"""Local evaluation of the conditions of `CRALP.Checks.Checks` on the recorded frozen data.

Not a proof and not a custody run: no interval arithmetic. The definitions below are written from
the Lean files (Entries, GammaSine, GammaEntries, PoleGamma, Assemble, FarSeries, FarOsc, FarPole,
FarMatrix, Checks), not from the record programs. Only the data come from the records.

usage: python3 CR-ALP_checks_eval.py SECTOR RECORD_TREE PACKAGE_DIR OUT.json
"""
import json, math, re, sys, time
from decimal import Decimal as D, getcontext
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np

getcontext().prec = 130
sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / 'formalization' / 'cr-alp'
SECTOR, TREE, PKG, OUT = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4]
even = SECTOR == '1'
t0 = time.time()


def log(*a):
    print('[%6.1fs]' % (time.time() - t0), *a, flush=True)


def rat(x):
    f = Fr(x)
    return D(f.numerator) / D(f.denominator)


# ---------------------------------------------------------------- elementary functions
def atan(x):
    k = 0
    while abs(x) > D('0.01'):
        x = x / (1 + (1 + x * x).sqrt())
        k += 1
    s, term, n, x2 = x, x, 1, x * x
    while abs(term) > D(10) ** -128:
        term *= -x2
        n += 2
        s += term / n
    return s * (2 ** k)


pi = 16 * atan(D(1) / 5) - 4 * atan(D(1) / 239)


def cos_sin(x):
    x = x - (x / (2 * pi)).to_integral_value() * 2 * pi
    c, s, term, n = D(1), D(0), D(1), 0
    while True:
        n += 1
        term = term * x / n
        r = n % 4
        if r == 1:
            s += term
        elif r == 2:
            c -= term
        elif r == 3:
            s -= term
        else:
            c += term
        if abs(term) < D(10) ** -128 and n > 8:
            return c, s


def bernoulli(m):
    B = [Fr(1)]
    for n in range(1, m + 1):
        B.append(-sum(Fr(math.comb(n + 1, k)) * B[k] for k in range(n)) / (n + 1))
    return B


KB, SHIFT = 45, 110
BER = bernoulli(2 * KB)
B2 = [rat(BER[2 * k]) for k in range(1, KB + 1)]


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cinv(a):
    d = a[0] * a[0] + a[1] * a[1]
    return (a[0] / d, -a[1] / d)


def digamma(x, y, want_deriv=False):
    """psi(x+iy) (and psi') for x > 0, by shift and the asymptotic series."""
    sr = si = D(0)
    tr = ti = D(0)
    y2 = y * y
    for n in range(SHIFT):
        u = x + n
        d = u * u + y2
        ir, ii = u / d, -y / d
        sr += ir
        si += ii
        if want_deriv:
            tr += ir * ir - ii * ii
            ti += 2 * ir * ii
    z = (x + SHIFT, y)
    iz = cinv(z)
    iz2 = cmul(iz, iz)
    lr = (z[0] * z[0] + y2).ln() / 2
    li = atan(y / z[0])
    pr, pim = lr - iz[0] / 2, li - iz[1] / 2
    pw = iz2
    for k in range(1, KB + 1):
        c = B2[k - 1] / (2 * k)
        pr -= c * pw[0]
        pim -= c * pw[1]
        pw = cmul(pw, iz2)
    psi = (pr - sr, pim - si)
    if not want_deriv:
        return psi
    dr, di = iz[0] + iz2[0] / 2, iz[1] + iz2[1] / 2
    pw = cmul(iz2, iz)
    for k in range(1, KB + 1):
        dr += B2[k - 1] * pw[0]
        di += B2[k - 1] * pw[1]
        pw = cmul(pw, iz2)
    return psi, (dr + tr, di + ti)


# ---------------------------------------------------------------- constants of the sector
a = D(11) / 10
sg = D(1) if even else D(-1)
lnpi = pi.ln()
sqrt_a = a.sqrt()


def ex_(x):
    return x.exp()


def cosh(x):
    return (ex_(x) + ex_(-x)) / 2


def sinh(x):
    return (ex_(x) - ex_(-x)) / 2


def P(x):
    return cosh(x / 2) if even else sinh(x / 2)


b0 = P(-a)
b1 = (sinh(-a / 2) if even else cosh(-a / 2)) / 2
NS = [2, 3, 4, 5, 7, 8, 9]
PR = {2: 2, 3: 3, 4: 2, 5: 5, 7: 7, 8: 2, 9: 3}
LN = {n: D(n).ln() for n in NS}
WT = {n: D(PR[n]).ln() / D(n).sqrt() for n in NS}


def v(j):
    return pi * j / (2 * a)


J = 2048
base = {n: cos_sin(pi * LN[n] / (2 * a)) for n in NS}
TR = {}
for n in NS:
    c, s = D(1), D(0)
    cb, sb = base[n]
    for j in range(1, J + 1):
        c, s = c * cb - s * sb, s * cb + c * sb
        TR[n, j] = (c, s)
assert max(abs(TR[9, J][0] - cos_sin(v(J) * LN[9])[0]), abs(TR[2, 7][1] - cos_sin(v(7) * LN[2])[1])) < D(10) ** -110


def bm(m):
    return 2 * m + D('0.5')


M_EXP = 68
EXPS = [ex_(-bm(m) * 2 * a) for m in range(M_EXP)]
assert EXPS[-1] < D(10) ** -120

psi_x = {x: digamma(rat(x), D(0))[0] for x in ('1/4', '1', '5/4', '3/2')}
g0 = psi_x['1/4'] - lnpi

freqs_all = [j for j in range(1, J + 1) if j % 2 == (1 if even else 0)]
low = [2 * i + (1 if even else 2) for i in range(43 if even else 42)]
nlow = len(low)
nbank = 382 if even else 383
bank = [2 * (j + nlow) + (1 if even else 2) for j in range(nbank)]
modes = low + bank
G = len(modes) + 1
POLE = G - 1
assert G == 426 and bank[-1] <= 850

PSI, PSID = {}, {}
bankset = set(modes)
for j in freqs_all:
    y = v(j) / 2
    if j in bankset:
        PSI[j], PSID[j] = digamma(D('0.25'), y, True)
    else:
        PSI[j] = digamma(D('0.25'), y)
log('digamma done')

Es = {j: sum(EXPS[m] / (bm(m) ** 2 + v(j) ** 2) for m in range(M_EXP)) for j in freqs_all}
Rs = {j: PSI[j][1] / (2 * v(j)) for j in freqs_all}
th = {j: sum(WT[n] * TR[n, j][1] for n in NS) for j in freqs_all}
AI = {j: v(j) * (Rs[j] - (-sg) * Es[j]) + th[j] for j in freqs_all}
AG = {j: v(j) * (Rs[j] + sg * Es[j]) for j in freqs_all}
cm = {j: 2 * v(j) * b0 / (sqrt_a * (v(j) ** 2 + D('0.25'))) for j in freqs_all}
gam = {j: PSI[j][0] - lnpi for j in freqs_all}
Bm_ = sinh(a) + sg * a


def parse_dcap():
    src = (LEAN / 'Comparator.lean').read_text()
    blk = src[src.index('noncomputable def Dcap'):]
    blk = blk[:blk.index('\n\n')]
    bands = [(int(e), rat(c)) for e, c in re.findall(r'if j ≤ (\d+) then ([\d/]+) else', blk)]
    last = rat(re.findall(r'else\s+([\d/]+)\s*$', blk.strip())[0])
    return bands, last


BANDS, LAST = parse_dcap()


def Dcap(j):
    for e, c in BANDS:
        if j <= e:
            return c
    return LAST


dc = rat('227867307/125000000')
capfar = D(21) / 8 + dc
assert Dcap(2049) == capfar


def wt(j):
    return Dcap(j) - D(21) / 8


S1c = 1 - D(2).ln()
S2c = 2 * psi_x['5/4'] - psi_x['1'] - psi_x['3/2']
S4c = pi ** 2 / 6 - 1 - 2 * (1 - D(2).ln())


def ec(n):
    beta = bm(n + 1)
    return sg * ex_(-beta * (2 * a)) * (beta * b0 - b1) / (beta ** 2 - D('0.25'))


def gpp(n):
    beta = bm(n + 1)
    return ex_(-beta * (2 * a)) * (beta * b0 - b1) ** 2 / (beta ** 2 - D('0.25')) ** 2


ECL = [ec(n) for n in range(M_EXP)]


def R2s(j):
    u = v(j)
    return PSI[j][1] / (4 * u ** 3) - PSID[j][0] / (8 * u ** 2)


def E2s(j):
    return sum(EXPS[m] / (bm(m) ** 2 + v(j) ** 2) ** 2 for m in range(M_EXP))


def pD(j):
    return sum(WT[n] * (((2 * a - LN[n]) * TR[n, j][0] + TR[n, j][1] / v(j)) / a) for n in NS)


def bD(j):
    return (2 * sg * cm[j] * cm[j] - pD(j)
            + (gam[j] - 2 / a * v(j) ** 2 * (R2s(j) - (-sg) * E2s(j))))


V = {j: v(j) for j in freqs_all}
V2 = {j: V[j] ** 2 for j in freqs_all}


def bN(i, j):
    return 2 * sg * cm[i] * cm[j] + -(2 / a) * (V[j] * AI[i] - V[i] * AI[j]) / (V2[j] - V2[i])


def pN(i, j):
    num = sum(WT[n] * (V[j] * TR[n, i][1] - V[i] * TR[n, j][1]) for n in NS)
    return (2 / a) * num / (V2[j] - V2[i])


# P(log n - a) and the pole-prime sum
Pn_ = {n: P(LN[n] - a) for n in NS}


def pMP(j):
    u = V[j]
    return sum(WT[n] * (2 * (u * (Pn_[n] + b0 * TR[n, j][0]) - b1 * TR[n, j][1])
                        / (sqrt_a * (u ** 2 + D('0.25')))) for n in NS)


def Ib_half():
    return ex_(-a / 2) * (a + sg * sinh(a))


def Lam(j):
    return gam[j] - g0


def EsP(j):
    u = V[j]
    den = u ** 2 + D('0.25')
    head = (Ib_half() - 2 * b0 + b1 * (S1c - (Rs[j] - 1 / den))
            + b0 / 4 * (S2c - (Lam(j) / (2 * u ** 2) - 2 / den))) / den
    return head - sum(ECL[n] / (bm(n + 1) ** 2 + u ** 2) for n in range(M_EXP - 1))


def Gam(j):
    return g0 * cm[j] + Lam(j) * (cm[j] - b0 / (sqrt_a * V[j])) - 2 * V[j] / sqrt_a * EsP(j)


GAM = {j: Gam(j) for j in freqs_all}
PMP = {j: pMP(j) for j in freqs_all}


def bMP(j):
    return 2 * sg * cm[j] * Bm_ - PMP[j] + GAM[j]


def Kh():
    em, ep = ex_(-a / 2) / 2, sg * ex_(a / 2) / 2
    return 2 * (em ** 2 * (ex_(2 * a) - 1 - 2 * a)
                + em * ep * ((2 * a) ** 2 / 2 + 2 * a - 1 + ex_(-(2 * a)))
                + ep ** 2 * (1 - (2 * a + 1) * ex_(-(2 * a))))


jtail = (-(Bm_) / 2 * S2c + 2 * b0 ** 2 * S1c + 2 * (b0 ** 2 / 4 - b1 ** 2) * S4c
         - 2 * sg * sum(gpp(n) for n in range(M_EXP - 1)))
pPP = sum(WT[n] * (2 * sinh(a - LN[n] / 2) + sg * ((2 * a - LN[n]) * cosh(LN[n] / 2))) for n in NS)
bPP = 2 * sg * Bm_ * Bm_ - pPP + (g0 * Bm_ + (4 * Bm_ - Kh()) + jtail)
parity_low = [i for i in freqs_all if i < 2049]
cPP = capfar * Bm_ + sum((Dcap(i) - capfar) * cm[i] ** 2 for i in parity_low) - pPP


def cMP(j):
    return Dcap(j) * cm[j] - PMP[j]


# ---------------------------------------------------------------- Gram matrices on the generators
SC = 10 ** 100
SCD = D(SC)


def fx(x):
    return int((x * SCD).to_integral_value())


def unfx(n, power=1):
    return D(int(n)) / SCD ** power


def zeros(r, c):
    out = np.empty((r, c), dtype=object)
    out.fill(0)
    return out


GB, GC = zeros(G, G), zeros(G, G)
for g, i in enumerate(modes):
    for h in range(g, G - 1):
        j = modes[h]
        if g == h:
            b_, c_ = bD(i), Dcap(i) - pD(i)
        else:
            b_, c_ = bN(i, j), -pN(i, j)
        GB[g, h] = GB[h, g] = fx(b_)
        GC[g, h] = GC[h, g] = fx(c_)
    GB[g, POLE] = GB[POLE, g] = fx(bMP(i))
    GC[g, POLE] = GC[POLE, g] = fx(cMP(i))
GB[POLE, POLE], GC[POLE, POLE] = fx(bPP), fx(cPP)
log('Gram matrices done')

# ---------------------------------------------------------------- data
Z = json.loads((TREE / 'custody/cr-alp-123z-signed-direction-specific/joint-repaired.json').read_text())['sectors'][SECTOR][0]
AC = json.loads((TREE / 'custody/cr-alp-123ac-response-defect/result.json').read_text())['sectors'][SECTOR]
AK = json.loads((TREE / 'custody/cr-alp-123ak-actual-schur/result.json').read_text())['sectors'][SECTOR]
AL = json.loads((TREE / 'custody/cr-alp-123al-metric-first/result.json').read_text())['sectors'][SECTOR]
vb = json.loads((PKG / 'cr_alp_049' / ('result_%s.json' % SECTOR)).read_text())
n = nlow
assert AC['bank_indices'] == bank
c_low = [cm[j] for j in low]
Bp = Bm_
st = Bp - sum(x * x for x in c_low)
c_bank = [cm[j] for j in bank]

# record basis -> Lean coordinates z (the low sine coefficients)
vs = int(vb['scale'])
VV = [[D(int(l)) / D(vs) for l, h in row] for row in vb['V']]
perm = AC['coordinate_order']
LL = [[rat(x) for x in row] for row in AC['LDL_lower']]
Vt = [[sum(VV[i][perm[l]] * LL[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
k0 = 0  # the record's distinguished mode is the lowest one


def adjust(col):
    d = list(col)
    d[k0] -= sum(col[i] * c_low[i] / c_low[k0] for i in range(n) if i != k0)
    return d


# the rows of V follow the record's mode order, which is not increasing (the first mode is last)
ids = next(b['ids'] for b in json.loads((PKG / 'cr_alp_046' / 'CR-ALP-046_full_E85_intervals.json').read_text())['blocks']
           if b['parity'] == int(SECTOR))
assert sorted(ids) == low
T = [adjust([Vt[ids.index(low[i])][col] for i in range(n)]) for col in range(n)]  # T[col][i]
Tm = [[T[col][i] for col in range(n)] for i in range(n)]
w = [rat(x) for x in AK['frame_roots']]
BG = D(int(AL['whitening_grid']))
BW = [[D(int(x)) / BG for x in row] for row in AL['whitening_matrix']]
# W_L = T diag(w) BW^T
Wl = [[sum(Tm[i][k] * w[k] * BW[u][k] for k in range(n)) for u in range(n)] for i in range(n)]
QG = D(int(AC['response_coordinate_grid']))
Qm = [[D(int(x)) / QG for x in row] for row in AC['response_transformed_coordinates']]
alpha = [(rat(t['alpha'][0]) + rat(t['alpha'][1])) / 2 for t in AC['tail_receipts']]


def solve(A, B):
    """Solve A X = B (rows of lists), partial pivoting."""
    m = len(A)
    M = [list(A[i]) + list(B[i]) for i in range(m)]
    for c in range(m):
        p = max(range(c, m), key=lambda r: abs(M[r][c]))
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [x / piv for x in M[c]]
        for r in range(m):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[m:] for row in M]


Tt = [list(r) for r in zip(*Tm)]
# Q_L T = Qm  <=>  T^t Q_L^t = Qm^t ;  lam^t T = alpha^t  <=>  T^t lam = alpha
QLt = solve(Tt, [list(r) for r in zip(*Qm)])
QL = [list(r) for r in zip(*QLt)]
lam = [r[0] for r in solve(Tt, [[x] for x in alpha])]
x_tr = [rat(Z['low_trial_coordinates'][str(j)]) for j in low]
d_tr = adjust(x_tr)
q_tr = [rat(Z['corrected_tail_coordinates'][str(j)]) for j in bank]
mu = (rat(Z['alpha'][0]) + rat(Z['alpha'][1])) / 2
log('data done')


# ---------------------------------------------------------------- coefficient vectors
def xV(z):
    return list(z) + [D(0)] * nbank + [-sum(z[i] * c_low[i] / Bp for i in range(n))]


def yq(q):
    kap = sum(q[j] * c_bank[j] / st for j in range(nbank))
    return [kap * c_low[i] for i in range(n)] + list(q) + [-kap]


def xf(d):
    return list(d) + [D(0)] * nbank + [(1 - sum(d[i] * c_low[i] for i in range(n))) / Bp]


def ei(i):
    return [D(1) if k == i else D(0) for k in range(n)]


def Qv(z):
    return [sum(QL[r][i] * z[i] for i in range(n)) for r in range(nbank)]


VX = [xV(ei(i)) for i in range(n)]
MY = [yq(Qv(ei(i))) for i in range(n)]
XF, YQ = xf(d_tr), yq(q_tr)
X = np.array([[fx(VX[i][g]) for i in range(n)] for g in range(G)], dtype=object)
Y = np.array([[fx(MY[i][g]) for i in range(n)] for g in range(G)], dtype=object)
xf_ = np.array([fx(t) for t in XF], dtype=object)
yq_ = np.array([fx(t) for t in YQ], dtype=object)

BX, BY, CY = GB.dot(X), GB.dot(Y), GC.dot(Y)
Em = X.T.dot(BX) - 2 * X.T.dot(BY) + Y.T.dot(CY)  # scale SC^3
resid = xf_.dot(BX) - xf_.dot(BY) + yq_.dot(BX) - yq_.dot(CY)
E0 = xf_.dot(GB.dot(xf_)) + 2 * xf_.dot(GB.dot(yq_)) + yq_.dot(GC.dot(yq_))
E0 = unfx(E0, 3)
log('E0', '%.12e' % E0)

# prefix rows
rows = [j for j in parity_low if j not in set(low)]
RB, RC = zeros(len(rows), G), zeros(len(rows), G)
pos = {j: g for g, j in enumerate(modes)}
mom_g = [cm[j] for j in modes] + [Bm_]
for r, j in enumerate(rows):
    for g, i in enumerate(modes):
        if i == j:
            b_, c_ = unfx(GB[g, g]), unfx(GC[g, g])
        elif j in pos:
            b_, c_ = unfx(GB[g, pos[j]]), unfx(GC[g, pos[j]])
        else:
            b_, c_ = bN(i, j), -pN(i, j)
        RB[r, g] = fx(b_ - 2 * sg * mom_g[g] * cm[j])
        RC[r, g] = fx(c_)
    RB[r, POLE] = fx(bMP(j) - 2 * sg * Bm_ * cm[j])
    RC[r, POLE] = fx(cMP(j))
log('prefix rows done', len(rows))
lam_ = np.array([fx(t) for t in lam], dtype=object)
cj = np.array([fx(cm[j]) for j in rows], dtype=object)
Zm = RB.dot(X) - RC.dot(Y) - np.outer(cj, lam_)  # scale SC^2
ee = RB.dot(xf_) + RC.dot(yq_) - cj * fx(mu)  # scale SC^2
log('prefix coefficients done')

Wm = np.array([[fx(x) for x in r] for r in Wl], dtype=object)
Gw = Wm.T.dot(Em).dot(Wm)  # scale SC^5
Gf = np.array([[float(unfx(x, 5)) for x in r] for r in Gw])
Gf = (Gf + Gf.T) / 2
ev = np.linalg.eigvalsh(Gf)
kappa = 1.000001 / ev[0]
log('whitened corrected energy: eigenvalues', ev[0], ev[-1], 'kappa', kappa)
Lc = np.linalg.cholesky(Gf)
Zw = Zm.dot(Wm)  # scale SC^3
Zf = np.array([[float(unfx(x, 3)) for x in r] for r in Zw])
sw = np.array([1 / math.sqrt(float(wt(j))) for j in rows])
Y1 = np.linalg.solve(Lc, (Zf * sw[:, None]).T)
p_pref = float(np.linalg.eigvalsh(Y1 @ Y1.T)[-1])
rw = Wm.T.dot(resid)  # scale SC^4
rf = np.array([float(unfx(x, 4)) for x in rw])
beta = float(np.sum(np.linalg.solve(Lc, rf) ** 2))
log('prefix ratio p', p_pref, 'residual beta', beta)
prefix_U = sum(unfx(ee[r], 2) ** 2 / wt(j) for r, j in enumerate(rows))


# ---------------------------------------------------------------- far tail
J0 = D(2047 + (0 if even else 1))
ORD = 32
nu2 = [v(j) ** 2 for j in modes]
nu1 = [v(j) for j in modes]
rr = (D(850) / 2049) ** 2
NU_POW = [[t ** l for l in range(ORD + 1)] for t in nu2]


def Nf(s):
    return ((D(11) / 15) ** (2 * s) / (2 * (2 * s - 1) * D(2047) ** (2 * s - 1))).sqrt()


IX = [(i, l) for i in range(3) for l in range(ORD + 1)]


def pw(s):
    return 2 * s[1] + 2 + (1 if s[0] == 0 else 0)


NF = {s: Nf(pw(s)) for s in IX}
FAC = [D(1), D(4) / 5, D(4)]
mAG = [AG[j] for j in modes]
mth = [th[j] for j in modes]


def Lw(x, y):
    return [x[k] * mAG[k] + (x[k] + y[k]) * mth[k] for k in range(G - 1)]


def H0(x, y, m, L):
    return -(2 / a) * sum(L) + (y[POLE] * (D(21) / 8 + dc) - m) * (2 * b0 / sqrt_a)


def qc_all(x, y):
    L = Lw(x, y)
    wv = [[L[k] * (nu2[k] + D('0.25')) for k in range(G - 1)],
          [x[k] * nu1[k] for k in range(G - 1)],
          [(x[k] + y[k]) * nu1[k] for k in range(G - 1)]]
    out = {}
    for i in range(3):
        for l in range(ORD + 1):
            if l < ORD:
                m = abs(sum(wv[i][k] * NU_POW[k][l] for k in range(G - 1)))
            else:
                m = sum(abs(wv[i][k]) * NU_POW[k][ORD] for k in range(G - 1)) / (1 - rr)
            out[i, l] = 2 / a * FAC[i] * m
    return out, L


D0c = Ib_half() - 2 * b0 + b1 * S1c + b0 / 4 * S2c
E2c = sum(abs(ECL[i]) * bm(i + 1) ** 2 for i in range(M_EXP - 1))
Dc_ = D0c - sum(ECL[: M_EXP - 1])
sumW = sum(WT.values())
gam2 = (4 * abs(b0) + abs(b0) / 2 + 2 * (abs(b1) + abs(b0) / 4)) / sqrt_a
gam3 = 2 * (abs(D0c) / 4 + E2c + abs(b1) + abs(b0) / 2) / sqrt_a
pr2 = 2 / sqrt_a * sum(WT[k] * abs(b1) for k in NS)
pr3 = 2 / sqrt_a * sum(WT[k] * ((abs(Pn_[k]) + abs(b0)) / 4) for k in NS)
theta = {k: pi * LN[k] / (2 * a) for k in NS}


def asin_(t):
    return abs(cos_sin(t)[1])


def kern(i, k):
    if i == k:
        return (1 / (2 * J0) + 1 / (J0 ** 2 * asin_(2 * theta[i]))) / 2
    return (1 / (J0 ** 2 * asin_(theta[i] - theta[k])) + 1 / (J0 ** 2 * asin_(theta[i] + theta[k]))) / 2


KERN = {(i, k): kern(i, k) for i in NS for k in NS}


def pole_norm(x, y, m, L):
    h0 = H0(x, y, m, L)
    xp, Tp = x[POLE], x[POLE] + y[POLE]
    B = xp * b0 / sqrt_a
    A = (h0 + B * (g0 + (J0 / (4 * a)).ln()) - 2 * xp * Dc_ / sqrt_a
         - 2 * Tp / sqrt_a * sum(WT[k] * Pn_[k] for k in NS))
    C = {k: -(2 * Tp / sqrt_a * b0 * WT[k]) for k in NS}
    Q = ((A * A + 2 * A * B + 2 * B * B) / (2 * J0) + (abs(A) + abs(B)) ** 2 / J0 ** 2
         + sum(2 * abs(C[i]) * (abs(A) + abs(B)) / (J0 ** 2 * asin_(theta[i])) for i in NS)
         + sum(abs(C[i]) * abs(C[k]) * KERN[i, k] for i in NS for k in NS))
    p2 = abs(xp) * gam2 + abs(Tp) * pr2
    p3 = abs(xp) * gam3 + abs(Tp) * pr3 + abs(h0) / 4
    lead = Q.sqrt() / (pi / (2 * a))
    return lead + p2 * Nf(2) + p3 * Nf(3), lead


sq = {s: D(0) for s in IX}
pn2 = lead2 = D(0)
for col in range(n):
    z = [Wl[i][col] for i in range(n)]
    x = xV(z)
    y = [-t for t in yq(Qv(z))]
    m = sum(lam[i] * z[i] for i in range(n))
    q_, L = qc_all(x, y)
    for s in IX:
        sq[s] += q_[s] ** 2
    pn_, ld = pole_norm(x, y, m, L)
    pn2 += pn_ ** 2
    lead2 += ld ** 2
Sbar = sum(sq[s].sqrt() * NF[s] for s in IX)
Pbar = pn2.sqrt()
parts = {name: float(sum(sq[i, l].sqrt() * NF[i, l] for l in range(ORD + 1)))
         for i, name in enumerate(('centred', 'gamma_sine', 'prime_sine'))}
tau = D(repr(float(kappa))) * (Sbar + Pbar) ** 2
tail_ratio = float(tau / dc)
log('far tail: Sbar', float(Sbar), parts, 'Pbar', float(Pbar), 'lead', float(lead2.sqrt()),
    'tau/dc', tail_ratio)

q_, L = qc_all(XF, YQ)
pn_, _ = pole_norm(XF, YQ, mu, L)
tT = (sum(q_[s] * NF[s] for s in IX) + pn_) ** 2

# ---------------------------------------------------------------- the conditions
rho_max, u_max, x_max = ((0.51, 0.43, 1e-20) if even else (0.45, 0.39, 1e-20))
rho = p_pref + tail_ratio
U = float((prefix_U + tT / dc) / E0)
res = {
    'sector': SECTOR, 'generators': G, 'low': n,
    'E0': '%.20e' % E0,
    'record_energy': Z['joint_energy_interval'][0] and float(rat(Z['joint_energy_interval'][0])),
    'whitened_eigen_min': float(ev[0]), 'whitened_eigen_max': float(ev[-1]),
    'kappa': float(kappa), 'p': p_pref, 'tail_tau_over_dc': tail_ratio,
    'cross_ratio': rho, 'rho_ceiling': rho_max,
    'U_over_E0': U, 'U_ceiling': u_max,
    'U_prefix_over_E0': float(prefix_U / E0), 'U_tail_over_E0': float(tT / dc / E0),
    'beta': beta, 'beta_limit': (1 - rho_max) * x_max * float(E0),
    'beta_over_limit': beta / ((1 - rho_max) * x_max * float(E0)),
    'series_parts': parts, 'Sbar': float(Sbar), 'Pbar': float(Pbar),
    'pass': {'value_pos': bool(E0 > 0), 'psd_basis': bool(ev[0] > 0), 'cross_ratio': rho <= rho_max,
             'U_le': U <= u_max, 'beta_le': beta <= (1 - rho_max) * x_max * float(E0)},
}
Path(OUT).write_text(json.dumps(res, indent=2) + '\n')
log(json.dumps(res, indent=2))
