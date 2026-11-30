"""Dry run of every condition of `CRALP.Checks.Checks`, outside Lean, in integer interval
arithmetic on the grid 10^-80.

Entry ranges come from the integer replicas of the Lean computations (the same numbers the kernel
would compute). The contraction uses lower endpoints and the error bound of `contract_sound`
(width 10^-68 times the sum of |column values|). Every other step is outward-rounded box
arithmetic. Certificates for `psd_of_cert` are built and tested with that lemma's inequality.

A passing run is evidence that the planned check can succeed. It is not a Lean proof: the code that
would perform these steps in the kernel is not written, and this script is checked only by me.

usage: python3 -B CR-ALP_checks_dryrun.py SECTOR DATA.json ALP_DIR OUT.json
DATA.json comes from CR-ALP_checks_dryrun_export.py.
"""
import json, sys, time
from decimal import Decimal as Dm, getcontext
from math import isqrt
from pathlib import Path

getcontext().prec = 200
sys.dont_write_bytecode = True
SECTOR, DATA, ALP, OUT = sys.argv[1], sys.argv[2], Path(sys.argv[3]), sys.argv[4]
sys.path[:0] = [str(ALP / 'freq'), str(ALP / 'pilot')]
import far_replica as R          # noqa: E402  (chains pp, pole, diag, freq)
import pilot_gen as PG           # noqa: E402

t0 = time.time()
def log(*a):
    print('[%6.1fs]' % (time.time() - t0), *a, flush=True)

e = SECTOR == '1'
S = R.S
add, sub, mul, div, neg, scale, divN, ofQ = R.add, R.sub, R.mul, R.div, R.neg, R.scale, R.divN, R.ofQ
ZERO, ONE = (0, 0), (S, S)

def pt(n):                       # exact grid number
    return (n, n)

def total(it):
    lo = hi = 0
    for a, b in it:
        lo += a
        hi += b
    return (lo, hi)

def absB(b):
    return R.absB(b)

def sqr(b):
    a = absB(b)
    return (R.fl(a[0] * a[0], S), R.ce(a[1] * a[1], S))

def sqrt_up(n):                  # smallest grid number >= sqrt(n / S)
    r = isqrt(n * S)
    return r if r * r == n * S else r + 1

def fv(n):
    return float(Dm(n) / Dm(S))

# ------------------------------------------------------------ data
data = json.loads(Path(DATA).read_text())
assert data['sector'] == SECTOR and data['grid_digits'] == 80
low, bank = data['low'], data['bank']
n, N = len(low), len(bank)
assert (n, N) == ((43, 382) if e else (42, 383))
assert low == [2 * i + (1 if e else 2) for i in range(n)]
assert bank == [2 * (j + n) + (1 if e else 2) for j in range(N)]
Q = [[int(x) for x in row] for row in data['Q']]          # N x n
qz = [int(x) for x in data['q']]
d = [int(x) for x in data['d']]
lam = [int(x) for x in data['lam']]
mu = int(data['mu'])
W = [[int(x) for x in row] for row in data['W']]          # n x n
modes = low + bank
rows = [R.jOf(e, m) for m in range(1024)]
assert set(modes) <= set(rows)
lowset, bankpos = set(low), {j: b for b, j in enumerate(bank)}

# ------------------------------------------------------------ boxes
freq, pole, cmb = {}, {}, {}
SA, b0 = R.SA, R.b0B(e)
for j in rows:
    v, a, th, ok = R.freq(e, j)
    assert ok
    freq[j] = (v, a, th)
    bmp, cp, ok = R.pole(e, j)
    assert ok
    pole[j] = (bmp, cp)
    cmb[j] = div(scale(2, mul(v, b0)), mul(SA, add(mul(v, v), ofQ(1, 4))))
log('frequency and pole boxes', len(rows))
diag = {}
for j in modes:
    bd, cd, ok = R.diag(e, j)
    assert ok
    diag[j] = (bd, cd)
log('diagonal boxes', len(diag))
Bm = R.bmB(e)
bPP, cPP = R.bppB(e), R.cppB(e)
sgi = 1 if e else -1
def sg(b):
    return b if e else neg(b)

# ------------------------------------------------------------ rows
WIDE = 10 ** 12                  # width allowed for one entry, grid units
Y0 = [[Q[b][k] for k in range(n)] + [qz[b]] for b in range(N)]   # N x (n+1)
K = n + 1
col = [[Y0[b][k] for b in range(N)] for k in range(K)]
abscol = [sum(map(abs, c)) for c in col]
widest = 0

def pair(i, j):                  # (rx, cx) boxes for i != j
    global widest
    r, c = PG.entry(freq[i], freq[j])
    w = max(r[1] - r[0], c[1] - c[0])
    if w > widest:
        widest = w
    return r, c

def contract(los, diag_at, diag_box):
    """Lower-endpoint sums against the 44 columns, as boxes on the grid."""
    out = []
    for k in range(K):
        c = col[k]
        s = sum(x * y for x, y in zip(los, c) if x)
        base = (R.fl(s - WIDE * abscol[k], S), R.ce(s + WIDE * abscol[k], S))
        if diag_at is not None:
            base = add(base, mul(diag_box, pt(c[diag_at])))
        out.append(base)
    return out

st = sub(Bm, total(sqr(cmb[i]) for i in low))
assert st[0] > 0
kap = [total(mul(pt(col[k][b]), div(cmb[bank[b]], st)) for b in range(N)) for k in range(K)]

CM = {}                          # CM[j][k] = (cE my_k)(j)
lowc, lowr = {}, {}              # entries of rows against the low modes
for j in rows:
    los = []
    for b, i in enumerate(bank):
        if i == j:
            los.append(0)
        else:
            c = pair(i, j)[1]
            assert c[1] - c[0] <= WIDE
            los.append(c[0])
    base = contract(los, bankpos.get(j), diag[j][1] if j in bankpos else None)
    rl, cl = [], []
    for i in low:
        if i == j:
            rl.append(None)
            cl.append(diag[j][1])
        else:
            r, c = pair(i, j)
            rl.append(r)
            cl.append(c)
    lowr[j], lowc[j] = rl, cl
    h = sub(total(mul(cmb[i], cl[a]) for a, i in enumerate(low)), pole[j][1])
    CM[j] = [add(base[k], mul(kap[k], h)) for k in range(K)]
log('correction rows done', len(rows), 'widest pair entry', widest)
# pole row of cE my
hP = sub(total(mul(cmb[i], pole[i][1]) for i in low), cPP)
CMpole = [add(total(mul(pole[bank[b]][1], pt(col[k][b])) for b in range(N)), mul(kap[k], hP))
          for k in range(K)]
CC = [[add(total(mul(pt(col[i][b]), CM[bank[b]][k]) for b in range(N)),
           mul(kap[i], sub(total(mul(cmb[l], CM[l][k]) for l in low), CMpole[k])))
       for k in range(K)] for i in range(K)]
log('cc(my, my) done')

# response rows: low modes and the pole function against my
BM = {}                          # BM[g][k] = (bE my_k)(g), g a low index 0..n-1 or 'P'
for a, g in enumerate(low):
    los = [pair(i, g)[0][0] for i in bank]
    base = contract(los, None, None)
    cmQ = [total(mul(cmb[bank[b]], pt(col[k][b])) for b in range(N)) for k in range(K)]
    h = total(mul(cmb[m], diag[g][0] if m == g else
                  add(lowr[g][c], scale(2, sg(mul(cmb[g], cmb[m])))))
              for c, m in enumerate(low))
    h = sub(h, pole[g][0])
    BM[a] = [add(add(base[k], scale(2, sg(mul(cmb[g], cmQ[k])))), mul(kap[k], h))
             for k in range(K)]
hQ = sub(total(mul(cmb[m], pole[m][0]) for m in low), bPP)
BM['P'] = [add(total(mul(pole[bank[b]][0], pt(col[k][b])) for b in range(N)), mul(kap[k], hQ))
           for k in range(K)]
log('response rows done')

def bE_low(a, c):
    i, m = low[a], low[c]
    if a == c:
        return diag[i][0]
    return add(lowr[i][c], scale(2, sg(mul(cmb[i], cmb[m]))))

BE = [[bE_low(a, c) for c in range(n)] for a in range(n)]
pv = [neg(div(cmb[i], Bm)) for i in low]                 # pole coefficient of vx_i
xfpole = div(sub(ONE, total(mul(pt(d[a]), cmb[i]) for a, i in enumerate(low))), Bm)

VV = [[add(add(BE[i][k], mul(pv[k], pole[low[i]][0])),
           add(mul(pv[i], pole[low[k]][0]), mul(mul(pv[i], pv[k]), bPP)))
       for k in range(n)] for i in range(n)]
VM = [[add(BM[i][k], mul(pv[i], BM['P'][k])) for k in range(K)] for i in range(n)]
Emat = [[add(sub(VV[i][k], scale(2, VM[i][k])), CC[i][k]) for k in range(n)] for i in range(n)]

# xf against low generators and the pole generator, under bE
xB = [add(total(mul(pt(d[a]), BE[a][c]) for a in range(n)), mul(xfpole, pole[low[c]][0]))
      for c in range(n)]
xBP = add(total(mul(pt(d[a]), pole[low[a]][0]) for a in range(n)), mul(xfpole, bPP))
bxv = [add(xB[i], mul(pv[i], xBP)) for i in range(n)]
def bxm(k):                      # bb(xf, my_k)
    return add(total(mul(pt(d[a]), BM[a][k]) for a in range(n)), mul(xfpole, BM['P'][k]))
resid = [add(sub(bxv[i], bxm(i)), sub(VM[i][n], CC[n][i])) for i in range(n)]
bxx = add(total(mul(pt(d[a]), xB[a]) for a in range(n)), mul(xfpole, xBP))
E0 = add(add(bxx, scale(2, bxm(n))), CC[n][n])
log('E0 range', fv(E0[0]), fv(E0[1]))
if E0[0] <= 0:                    # nothing further can pass
    Path(OUT).write_text(json.dumps({'sector': SECTOR, 'E0': [fv(E0[0]), fv(E0[1])],
                                     'conditions': {'value_pos': False}, 'all_pass': False}) + '\n')
    sys.exit(0)

# response coefficients at the tail frequencies
Tl = [j for j in rows if j not in lowset]
Z, ee = [], []
polev = {}
for j in Tl:
    prow = sub(pole[j][0], scale(2, sg(mul(Bm, cmb[j]))))     # rx(pole, j)
    rl = lowr[j]
    z = []
    for i in range(n):
        rowR = add(rl[i], mul(pv[i], prow))
        z.append(sub(sub(rowR, CM[j][i]), mul(cmb[j], pt(lam[i]))))
    Z.append(z)
    rowRx = add(total(mul(pt(d[a]), rl[a]) for a in range(n)), mul(xfpole, prow))
    ee.append(sub(add(rowRx, CM[j][n]), mul(cmb[j], pt(mu))))
wt = [(R.dcap(j)[0] * 8 - 21 * R.dcap(j)[1], 8 * R.dcap(j)[1]) for j in Tl]
assert all(p > 0 for p, q in wt)
iw = [ofQ(q, p) for p, q in wt]
Zw = [[mul(z, w) for z in zr] for zr, w in zip(Z, iw)]
Gp = [[None] * n for _ in range(n)]
for i in range(n):
    for k in range(i, n):
        Gp[i][k] = Gp[k][i] = total(mul(Zw[r][i], Z[r][k]) for r in range(len(Tl)))
prefix_U = total(mul(sqr(x), w) for x, w in zip(ee, iw))
log('prefix coefficients, Gram, trial residual done; tail rows', len(Tl))

# ------------------------------------------------------------ psd certificates
def mid_rad(M):
    A0 = [[(M[i][k][0] + M[i][k][1]) // 2 for k in range(n)] for i in range(n)]
    Rd = [[max(M[i][k][1] - A0[i][k], A0[i][k] - M[i][k][0]) for k in range(n)] for i in range(n)]
    return A0, Rd

def cholesky(A):
    """lower factor of a symmetric matrix in Decimal; None if a pivot is not positive"""
    L = [[Dm(0)] * n for _ in range(n)]
    for i in range(n):
        for k in range(i + 1):
            s = A[i][k] - sum(L[i][m] * L[k][m] for m in range(k))
            if i == k:
                if s <= 0:
                    return None
                L[i][i] = s.sqrt()
            else:
                L[i][k] = s / L[k][k]
    return L

def certify(M, name):
    """`psd_of_cert` on the box matrix M; returns the report."""
    A0, Rd = mid_rad(M)
    off = [sum((Rd[i][k] + Rd[k][i]) // 2 + 1 for k in range(n) if k != i) + Rd[i][i]
           for i in range(n)]
    S2 = Dm(S)
    sym = [[Dm(A0[i][k] + A0[k][i]) / 2 / S2 for k in range(n)] for i in range(n)]
    for factor in (4, 2):
        shift = [factor * off[i] + 10 ** 6 for i in range(n)]
        B = [[sym[i][k] - (Dm(shift[i]) / S2 if i == k else 0) for k in range(n)]
             for i in range(n)]
        L = cholesky(B)
        if L is None:
            continue
        Li = [[int((x * S2).to_integral_value()) for x in row] for row in L]
        # N = A0 - L L^T on the grid 10^-160, exactly
        Nm = [[A0[i][k] * S - sum(Li[i][s] * Li[k][s] for s in range(n)) for k in range(n)]
              for i in range(n)]
        margin = []
        for i in range(n):
            lhs2 = 2 * Rd[i][i] * S + sum(abs(Nm[i][k] + Nm[k][i]) + (Rd[i][k] + Rd[k][i]) * S
                                          for k in range(n) if k != i)
            margin.append(2 * Nm[i][i] - lhs2)
        ok = min(margin) >= 0
        return {'name': name, 'certified': ok, 'shift_factor': factor,
                'max_radius': fv(max(max(r) for r in Rd)),
                'largest_row_radius': fv(max(off)),
                'smallest_diagonal': min(fv(A0[i][i]) for i in range(n)),
                'digits_of_L': max(len(str(abs(x))) for row in Li for x in row)}
    return {'name': name, 'certified': False, 'reason': 'Cholesky failed after shift',
            'largest_row_radius': fv(max(off))}

def smallest_eig(sym):
    """smallest eigenvalue of a symmetric Decimal matrix, by bisection with Cholesky"""
    def pd(t):
        return cholesky([[sym[i][k] - (t if i == k else 0) for k in range(n)]
                         for i in range(n)]) is not None
    hi = min(sym[i][i] for i in range(n))
    lo = hi
    while not pd(lo):
        lo = lo / 2 if lo > Dm('1e-150') else Dm(0) if lo > 0 else -1
    for _ in range(40):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if pd(m) else (lo, m)
    return lo

S2 = Dm(S)
Ec, Er = mid_rad(Emat)
Esym = [[Dm(Ec[i][k] + Ec[k][i]) / 2 / S2 for k in range(n)] for i in range(n)]
Wd = [[Dm(W[i][k]) / S2 for k in range(n)] for i in range(n)]

def congr(M):                    # W^T M W in Decimal
    MW = [[sum(M[i][m] * Wd[m][k] for m in range(n)) for k in range(n)] for i in range(n)]
    return [[sum(Wd[m][i] * MW[m][k] for m in range(n)) for k in range(n)] for i in range(n)]

Gw = congr(Esym)
Gw = [[(Gw[i][k] + Gw[k][i]) / 2 for k in range(n)] for i in range(n)]
g_min = smallest_eig(Gw)
log('smallest eigenvalue of W^T Emat W', float(g_min))
log('smallest eigenvalue of Emat itself', float(smallest_eig(Esym)))

# H: symmetric midpoint of Emat, lowered on the diagonal by enough to cover the radius
rad_row = [sum((Er[i][k] + Er[k][i]) // 2 + 2 for k in range(n)) + Er[i][i] for i in range(n)]
H = [[(Ec[i][k] + Ec[k][i]) // 2 for k in range(n)] for i in range(n)]
for i in range(n):
    H[i][i] -= 4 * rad_row[i] + 10 ** 6
corrected = certify([[sub(Emat[i][k], pt(H[i][k])) for k in range(n)] for i in range(n)],
                    'psd_corrected')
# psd_corrected has a diagonal middle part; no factor is needed there
A0, Rd = mid_rad([[sub(Emat[i][k], pt(H[i][k])) for k in range(n)] for i in range(n)])
marg = [2 * A0[i][i] - (2 * Rd[i][i] + sum(abs(A0[i][k] + A0[k][i]) + Rd[i][k] + Rd[k][i]
                                           for k in range(n) if k != i)) for i in range(n)]
corrected = {'name': 'psd_corrected', 'certified': min(marg) >= 0, 'factor_L': 'zero',
             'largest_row_radius': fv(max(rad_row))}
log(corrected)

Hd = [[Dm(H[i][k]) / S2 for k in range(n)] for i in range(n)]
Hw = congr(Hd)
Hw = [[(Hw[i][k] + Hw[k][i]) / 2 for k in range(n)] for i in range(n)]
h_min = smallest_eig(Hw)
KAPPA = Dm('1.001') / h_min
ki = int((KAPPA * S2).to_integral_value())
# kappa W^T H W - 1, exactly (grid 10^-320)
HW = [[sum(H[i][m] * W[m][k] for m in range(n)) for k in range(n)] for i in range(n)]
WHW = [[sum(W[m][i] * HW[m][k] for m in range(n)) for k in range(n)] for i in range(n)]
basis_box = [[(R.fl(ki * WHW[i][k] - (S ** 4 if i == k else 0), S ** 3),
               R.ce(ki * WHW[i][k] - (S ** 4 if i == k else 0), S ** 3)) for k in range(n)]
             for i in range(n)]
basis = certify(basis_box, 'psd_basis')
log('kappa', float(KAPPA), basis)

def eig_ratio(M_box):            # largest generalized eigenvalue of (M, H)
    A0, _ = mid_rad(M_box)
    sym = [[Dm(A0[i][k] + A0[k][i]) / 2 / S2 for k in range(n)] for i in range(n)]
    lo, hi = Dm(0), Dm(2)
    for _ in range(40):
        m = (lo + hi) / 2
        ok = cholesky([[m * Hd[i][k] - sym[i][k] for k in range(n)] for i in range(n)]) is not None
        lo, hi = (lo, m) if ok else (m, hi)
    return hi

p_eig = eig_ratio(Gp)
P = p_eig + Dm('0.001')
pi_ = int((P * S2).to_integral_value())
prefix = certify([[sub(mul(pt(pi_), pt(H[i][k])), Gp[i][k]) for k in range(n)] for i in range(n)],
                 'psd_prefix')
log('p', float(p_eig), '-> chosen', float(P), prefix)

# beta
rc = [Dm((x[0] + x[1]) // 2) / S2 for x in resid]
LH = cholesky([[(Hd[i][k] + Hd[k][i]) / 2 for k in range(n)] for i in range(n)])
yv = []
for i in range(n):
    yv.append((rc[i] - sum(LH[i][m] * yv[m] for m in range(i))) / LH[i][i])
beta_min = sum(y * y for y in yv)
rho_max, u_max = ((51, 43) if e else (45, 39))
x_max = Dm('1e-20')
E0lo = Dm(E0[0]) / S2
beta_limit = (1 - Dm(rho_max) / 100) * x_max * E0lo
BETA = beta_limit / 2
bi = int((BETA * S2).to_integral_value())
# The matrix is far below the grid (about 1e-90), so it is certified after multiplying by 10^80:
# the products below are exact integers on the grid 10^-160, read as numbers on the grid 10^-80.
def rr_entry(i, k):
    prods = [x * y for x in resid[i] for y in resid[k]]
    return (bi * H[i][k] - max(prods), bi * H[i][k] - min(prods))
rr_box = [[rr_entry(i, k) for k in range(n)] for i in range(n)]
residual = certify(rr_box, 'psd_residual')
log('beta needed', float(beta_min), 'chosen', float(BETA), residual)
resid_rad = fv(max(x[1] - x[0] for x in resid))

# ------------------------------------------------------------ far tail
ORD = 32
AG = {j: sub(freq[j][1], freq[j][2]) for j in modes}
th = {j: freq[j][2] for j in modes}
nu = {j: freq[j][0] for j in modes}
cwf = {j: add(mul(nu[j], nu[j]), ofQ(1, 4)) for j in modes}
step = {j: divN(mul(nu[j], nu[j]), 1214 ** 2) for j in modes}    # (nu/1214)^2
assert all(step[j][1] <= S for j in modes)
powr = {}
for j in modes:
    p = ONE
    pl = []
    for l in range(ORD + 1):
        pl.append(p)
        p = mul(p, step[j])
    powr[j] = pl
rr = ofQ(850 ** 2, 2049 ** 2)
two_a = ofQ(20, 11)
FAC = [ONE, ofQ(4, 5), ofQ(4, 1)]
NFL = {(l, k): R.nfLit(l, k) for l in range(ORD + 1) for k in (2, 3)}
kdc = R.KB                       # 21/8 + dc

def tail_inputs(xl, xp, Yv, yp, m):
    """xl: low x (boxes); xp, yp: pole x, y; Yv: y at the modes (boxes); m: the multiplier"""
    x = {j: (xl[a] if a < n else ZERO) for a, j in enumerate(modes)}
    y = {j: Yv[a] for a, j in enumerate(modes)}
    Lw = {j: add(mul(x[j], AG[j]), mul(add(x[j], y[j]), th[j])) for j in modes}
    wv = [{j: mul(Lw[j], cwf[j]) for j in modes},
          {j: mul(x[j], nu[j]) for j in modes},
          {j: mul(add(x[j], y[j]), nu[j]) for j in modes}]
    qc = {}
    for i in range(3):
        f = mul(two_a, FAC[i])
        for l in range(ORD + 1):
            if l < ORD:
                s = absB(total(mul(wv[i][j], powr[j][l]) for j in modes))
            else:
                s = div(total(mul(absB(wv[i][j]), powr[j][l]) for j in modes), sub(ONE, rr))
            qc[i, l] = mul(f, s)
    h0 = add(neg(mul(two_a, total(Lw.values()))),
             mul(sub(mul(yp, kdc), m), div(scale(2, b0), SA)))
    return qc, h0

SINB = {k: absB(R.sinB(k)) for k in R.PRIMES}
KERN = {(a, b): R.kernB(e, a, b) for a in R.PRIMES for b in R.PRIMES}
J = 2047 if e else 2048
Dc, logJ, wbt = R.dcB(e), R.logJB(e), R.wbtB(e)
gam2, gam3, pr2, pr3 = R.gam2B(e), R.gam3B(e), R.pr2B(e), R.pr3B(e)
G0 = R.G0
V1 = R.V1                        # pi / (2a)

def Pn(xp, yp, h0):
    Tp = add(xp, yp)
    B = div(mul(xp, b0), SA)
    A = add(h0, mul(B, add(G0, logJ)))
    A = sub(A, div(scale(2, mul(xp, Dc)), SA))
    A = sub(A, mul(div(scale(2, Tp), SA), wbt))
    C = {k: neg(mul(mul(div(scale(2, Tp), SA), b0), R.WW[k])) for k in R.PRIMES}
    aA, aB = absB(A), absB(B)
    ss = add(aA, aB)
    Qv = divN(add(add(sqr(A), scale(2, mul(A, B))), scale(2, sqr(B))), 2 * J)
    Qv = add(Qv, divN(sqr(ss), J * J))
    Qv = add(Qv, total(div(scale(2, mul(absB(C[i]), ss)), scale(J * J, SINB[i]))
                       for i in R.PRIMES))
    Qv = add(Qv, total(mul(mul(absB(C[i]), absB(C[k])), KERN[i, k])
                       for i in R.PRIMES for k in R.PRIMES))
    assert Qv[1] >= 0
    lead = div(pt(sqrt_up(Qv[1])), V1)
    p2 = add(mul(absB(xp), gam2), mul(absB(Tp), pr2))
    p3 = add(add(mul(absB(xp), gam3), mul(absB(Tp), pr3)), divN(absB(h0), 4))
    return add(add(lead, mul(p2, NFL[0, 2])), mul(p3, NFL[0, 3]))

def kap_of(vec):                 # sum vec_b cm_b / st, vec on the grid 10^-160
    return total(mul((R.fl(vec[b], S), R.ce(vec[b], S)), div(cmb[bank[b]], st)) for b in range(N))

sq = {(i, l): 0 for i in range(3) for l in range(ORD + 1)}
pn2 = 0
for c in range(n):
    z = [W[i][c] for i in range(n)]
    Qz = [sum(Q[b][i] * z[i] for i in range(n)) for b in range(N)]      # grid 10^-160
    kq = kap_of(Qz)
    xp = neg(total(mul(pt(z[i]), div(cmb[low[i]], Bm)) for i in range(n)))
    # Y = -yq(Qz)
    Yv = [neg(mul(kq, cmb[low[a]])) for a in range(n)] + \
         [neg((R.fl(Qz[b], S), R.ce(Qz[b], S))) for b in range(N)]
    yp = kq
    m = total(mul(pt(lam[i]), pt(z[i])) for i in range(n))
    qc, h0 = tail_inputs([pt(z[a]) for a in range(n)], xp, Yv, yp, m)
    for key in sq:
        sq[key] += sqr(qc[key])[1]
    pn2 += sqr(Pn(xp, yp, h0))[1]
Sbar = total(mul(pt(sqrt_up(sq[i, l])), NFL[l, 3 if i == 0 else 2])
             for i in range(3) for l in range(ORD + 1))
Pbar = pt(sqrt_up(pn2))
tau = mul(pt(ki), sqr(add(Sbar, Pbar)))
dc = ofQ(227867307, 125000000)
tail_ratio = div(tau, dc)
log('Sbar', fv(Sbar[1]), 'Pbar', fv(Pbar[1]), 'tau/dc', fv(tail_ratio[1]))

# trial: x = xf(d), y = yq(q)
kq = kap[n]
Yv = [mul(kq, cmb[low[a]]) for a in range(n)] + [pt(qz[b]) for b in range(N)]
qc, h0 = tail_inputs([pt(d[a]) for a in range(n)], xfpole, Yv, neg(kq), pt(mu))
ser = total(mul(qc[i, l], NFL[l, 3 if i == 0 else 2]) for i in range(3) for l in range(ORD + 1))
tT = sqr(add(ser, Pn(xfpole, neg(kq), h0)))
U = add(prefix_U, div(tT, dc))
U_ratio = U[1] / E0[0]
cross = float(P) + fv(tail_ratio[1])
cross_exact = pi_ + tail_ratio[1] <= R.fl(rho_max * S, 100)
U_ok = U[1] * 100 <= u_max * E0[0]
beta_ok = bi * 10 ** 20 * 100 * S <= (100 - rho_max) * E0[0] * S

conditions = {
    'inv (follows from psd_basis)': basis['certified'],
    'kappa_pos': ki > 0,
    'beta_nonneg': bi >= 0,
    'psd_corrected': corrected['certified'],
    'psd_basis': basis['certified'],
    'psd_prefix': prefix['certified'],
    'psd_residual': residual['certified'],
    'cross_ratio': cross_exact,
    'value_pos': E0[0] > 0,
    'U_le': U_ok,
    'beta_le': beta_ok,
}
res = {'sector': SECTOR, 'rows': len(rows), 'tail_rows': len(Tl), 'columns': K,
       'widest_pair_entry_units': widest, 'allowed_units': WIDE,
       'E0': [str(Dm(E0[0]) / S2)[:30], str(Dm(E0[1]) / S2)[:30]],
       'E0_relative_width': float(Dm(E0[1] - E0[0]) / Dm(E0[0])),
       'residual_width': resid_rad,
       'kappa': float(KAPPA), 'p_needed': float(p_eig), 'p_chosen': float(P),
       'Sbar': fv(Sbar[1]), 'Pbar': fv(Pbar[1]), 'tau_over_dc': fv(tail_ratio[1]),
       'cross_ratio': cross, 'cross_limit': rho_max / 100,
       'U_over_E0': U_ratio, 'U_limit': u_max / 100,
       'beta_needed_over_limit': float(beta_min / beta_limit),
       'certificates': [corrected, basis, prefix, residual],
       'conditions': conditions, 'all_pass': all(conditions.values()),
       'seconds': round(time.time() - t0, 1)}
Path(OUT).write_text(json.dumps(res, indent=2) + '\n')
log(json.dumps(res, indent=2))
