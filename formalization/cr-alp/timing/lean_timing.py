#!/usr/bin/env python3
"""Time the Lean kernel on small slices of the integer work behind the CR-ALP checks.

Core Lean only (no mathlib). Timing only: the files prove integer identities, nothing about CR-ALP.
Each case is compiled twice, with and without its theorems, so that parsing and elaborating the
data can be separated from kernel checking.

usage: lean_timing.py OUTDIR [--generate-only]
"""
import json, random, subprocess, sys, time
from fractions import Fraction
from math import comb
from pathlib import Path

S = 10 ** 80            # grid of the reduced-precision trial
SHIFT, M = 128, 24      # digamma shift and Bernoulli terms that passed the precision screening
rng = random.Random(20261129)
out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)

HEAD = """set_option maxRecDepth 200000
set_option maxHeartbeats 0
structure Grid where
  lo : Int
  hi : Int
  deriving DecidableEq
def S : Int := %d
def point (z : Int) : Grid := ⟨z*S, z*S⟩
def plus (a b : Grid) : Grid := ⟨a.lo+b.lo, a.hi+b.hi⟩
def minus (a b : Grid) : Grid := ⟨a.lo-b.hi, a.hi-b.lo⟩
def negative (a : Grid) : Grid := ⟨-a.hi, -a.lo⟩
def fl (n d : Int) : Int := n / d
def ce (n d : Int) : Int := -((-n) / d)
def lo4 (a b c d : Int) : Int := min (min a b) (min c d)
def hi4 (a b c d : Int) : Int := max (max a b) (max c d)
def gmul (a b : Grid) : Grid :=
  ⟨fl (lo4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) S,
   ce (hi4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) S⟩
def gdiv (a b : Grid) : Grid :=
  ⟨lo4 (fl (a.lo*S) b.lo) (fl (a.lo*S) b.hi) (fl (a.hi*S) b.lo) (fl (a.hi*S) b.hi),
   hi4 (ce (a.lo*S) b.lo) (ce (a.lo*S) b.hi) (ce (a.hi*S) b.lo) (ce (a.hi*S) b.hi)⟩
""" % S


def i(z):
    return str(z) if z >= 0 else '(%d)' % z


def box(g):
    return '⟨%s, %s⟩' % (i(g[0]), i(g[1]))


# the same operations in Python
def point(z): return (z * S, z * S)
def plus(a, b): return (a[0] + b[0], a[1] + b[1])
def minus(a, b): return (a[0] - b[1], a[1] - b[0])
def negative(a): return (-a[1], -a[0])
def fl(n, d): assert d > 0; return n // d
def ce(n, d): return -((-n) // d)
def gmul(a, b):
    z = [x * y for x in a for y in b]
    return (fl(min(z), S), ce(max(z), S))
def gdiv(a, b):
    assert b[0] > 0 and b[1] > 0
    return (min(fl(x * S, y) for x in a for y in b), max(ce(x * S, y) for x in a for y in b))


def rnd(scale=S, signed=True):
    v = rng.randrange(scale // 10, scale)
    return -v if signed and rng.random() < .5 else v


def thin(v):
    return (v, v + rng.randrange(1, 1000))


cases = {}


def case(name, defs, theorems, units, unit_name):
    cases[name] = dict(units=units, unit=unit_name)
    (out / (name + '_data.lean')).write_text(HEAD + defs)
    (out / (name + '.lean')).write_text(HEAD + defs + theorems)


# ---- 1. exact dot products: the shape of every contraction in Emat, the prefix rows and Gp
def dot_case(name, depth, blocks):
    defs = ["inductive T where\n  | l (a b : Int)\n  | n (x y : T)\n"
            "def dot : T → Int\n  | .l a b => a*b\n  | .n x y => dot x + dot y\n"]
    thms = []
    for blk in range(blocks):
        total, subs = 0, []
        for c in range(2 ** (depth - 8)):
            def build(d):
                nonlocal total
                if d == 0:
                    a, b = rnd(), rnd()
                    total += a * b
                    return '.l %s %s' % (i(a), i(b))
                return '.n (%s) (%s)' % (build(d - 1), build(d - 1))
            subs.append('t%d_%d' % (blk, c))
            defs.append('def %s : T := %s\n' % (subs[-1], build(8)))

        def join(xs):
            return xs[0] if len(xs) == 1 else '(.n %s %s)' % (join(xs[:len(xs) // 2]), join(xs[len(xs) // 2:]))
        defs.append('def t%d : T := %s\n' % (blk, join(subs)))
        thms.append('theorem d%d : dot t%d = %s := by decide +kernel\n' % (blk, blk, i(total)))
    case(name, ''.join(defs), ''.join(thms), blocks * 2 ** depth, 'multiply-add')


dot_case('dot_2e11', 11, 1)
dot_case('dot_2e13', 13, 1)
dot_case('dot_2e15', 15, 1)
dot_case('dot_8x2e12', 12, 8)


# ---- 2. one matrix entry from per-frequency aggregates: a divided difference with a division
def entry_case(name, count, chunk):
    defs, thms = [], []
    rows = []
    for _ in range(count):
        a, b = sorted(rng.sample(range(1, 2049), 2))
        vi, vj = thin(a * 14279966607226332902 * S // 10 ** 19), thin(b * 14279966607226332902 * S // 10 ** 19)
        Ai, Aj = thin(rnd()), thin(rnd())
        num = minus(gmul(vj, Ai), gmul(vi, Aj))
        den = minus(gmul(vj, vj), gmul(vi, vi))
        res = gdiv(gmul(point(-2), num), den)
        rows.append('⟨%s, %s, %s, %s, %s⟩' % (box(vi), box(vj), box(Ai), box(Aj), box(res)))
    defs.append("structure E where\n  vi : Grid\n  vj : Grid\n  ai : Grid\n  aj : Grid\n  out : Grid\n"
                "def ok (e : E) : Bool :=\n  decide (gdiv (gmul (point (-2)) (minus (gmul e.vj e.ai) (gmul e.vi e.aj)))\n"
                "    (minus (gmul e.vj e.vj) (gmul e.vi e.vi)) = e.out)\n"
                "def allOk : List E → Bool\n  | [] => true\n  | e :: r => ok e && allOk r\n")
    for c in range(0, count, chunk):
        k = c // chunk
        defs.append('def es%d : List E := [%s]\n' % (k, ',\n  '.join(rows[c:c + chunk])))
        thms.append('theorem e%d : allOk es%d = true := by decide +kernel\n' % (k, k))
    case(name, ''.join(defs), ''.join(thms), count, 'entry')


entry_case('entry_1024', 1024, 128)
entry_case('entry_4096', 4096, 128)


# ---- 3. one series step with the accumulator as a literal witness (log, atan, sin, cos)
def series_case(name, evals, steps):
    defs = ["def stepsOk (x : Grid) : List Grid → List Grid → Bool\n"
            "  | c :: cs, a :: b :: r => decide (a = plus c (gmul x b)) && stepsOk x cs (b :: r)\n"
            "  | _, _ => true\n"]
    thms = []
    for e in range(evals):
        x = thin(rnd(S // 10, False))
        cs = [thin(rnd()) for _ in range(steps)]
        acc = [thin(rnd())]
        for c in reversed(cs):
            acc.append(plus(c, gmul(x, acc[-1])))
        acc.reverse()
        defs.append('def x%d : Grid := %s\ndef c%d : List Grid := [%s]\ndef a%d : List Grid := [%s]\n'
                    % (e, box(x), e, ', '.join(map(box, cs)), e, ', '.join(map(box, acc))))
        thms.append('theorem s%d : stepsOk x%d c%d a%d = true := by decide +kernel\n' % (e, e, e, e))
    case(name, ''.join(defs), ''.join(thms), evals * steps, 'series step')


series_case('series_32x90', 32, 90)


# ---- 4. the digamma/trigamma finite expression at one frequency, in the receivers' shape
def bernoulli(n):
    B = [Fraction(1)]
    for m in range(1, n + 1):
        B.append(-sum(comb(m + 1, k) * B[k] for k in range(m)) / (m + 1))
    return B


def psi_case(name, js):
    B = bernoulli(2 * M)
    num = [B[2 * (k + 1)].numerator for k in range(M)]
    dn = [B[2 * (k + 1)].denominator for k in range(M)]
    bg = [gdiv(point(num[k]), point(dn[k] * 2 * (k + 1))) for k in range(M)]
    bb = [gdiv(point(num[k]), point(dn[k])) for k in range(M)]
    nu = thin(14279966607226332902 * S // 10 ** 19)
    defs = [("def nu : Grid := %s\ndef bg : List Grid := [%s]\ndef bb : List Grid := [%s]\n"
             "def halfG (j : Int) : Grid := gdiv (gmul (point j) nu) (point 2)\n"
             "def sx (m : Nat) : Grid := gdiv (point (4*(m:Int)+1)) (point 4)\n"
             "def den (y : Grid) (m : Nat) : Grid := plus (gmul (sx m) (sx m)) (gmul y y)\n"
             "def h0 (y : Grid) (m : Nat) : Grid := gdiv (sx m) (den y m)\n"
             "def h1 (y : Grid) (m : Nat) : Grid := gdiv (negative y) (den y m)\n"
             "def ht (y : Grid) (m : Nat) : Grid := minus (gmul (h0 y m) (h0 y m)) (gmul (h1 y m) (h1 y m))\n"
             "def gsum (f : Nat → Grid) : Nat → Grid\n  | 0 => point 0\n  | n+1 => plus (gsum f n) (f n)\n"
             "def dotG : List Grid → List Grid → Grid\n  | c :: cs, p :: ps => plus (gmul c p) (dotG cs ps)\n  | _, _ => point 0\n"
             "def powOk (u0 u1 : Grid) : List Grid → List Grid → Bool\n"
             "  | a :: a' :: r, b :: b' :: s =>\n"
             "    decide (a' = minus (gmul a u0) (gmul b u1)) && decide (b' = plus (gmul a u1) (gmul b u0))\n"
             "      && powOk u0 u1 (a' :: r) (b' :: s)\n  | _, _ => true\n")
            % (box(nu), ', '.join(map(box, bg)), ', '.join(map(box, bb)))]
    thms = []
    for j in js:
        y = gdiv(gmul(point(j), nu), point(2))
        h = []
        for m in range(SHIFT + 1):
            sx = gdiv(point(4 * m + 1), point(4))
            d = plus(gmul(sx, sx), gmul(y, y))
            a, b = gdiv(sx, d), gdiv(negative(y), d)
            h.append((a, b, minus(gmul(a, a), gmul(b, b))))
        z0, z1, u0 = h[SHIFT]
        u1 = plus(gmul(z0, z1), gmul(z1, z0))
        p = [(u0, u1)]
        for _ in range(M - 1):
            a, b = p[-1]
            p.append((minus(gmul(a, u0), gmul(b, u1)), plus(gmul(a, u1), gmul(b, u0))))
        lr, li = thin(rnd(S, False)), thin(rnd(S, False))

        def gsum(vals):
            t = point(0)
            for v in vals:
                t = plus(t, v)
            return t

        def dotG(cs, ps):
            t = point(0)
            for c, q in reversed(list(zip(cs, ps))):
                t = plus(gmul(c, q), t)
            return t
        re = minus(minus(minus(lr, gdiv(z0, point(2))), dotG(bg, [q[0] for q in p])), gsum([v[0] for v in h[:SHIFT]]))
        im = minus(minus(minus(li, gdiv(z1, point(2))), dotG(bg, [q[1] for q in p])), gsum([v[1] for v in h[:SHIFT]]))
        tr = plus(plus(plus(z0, gdiv(u0, point(2))),
                       dotG(bb, [minus(gmul(q[0], z0), gmul(q[1], z1)) for q in p])), gsum([v[2] for v in h[:SHIFT]]))
        n = 'j%d' % j
        for lab, val in (('y', y), ('z0', z0), ('z1', z1), ('u0', u0), ('u1', u1), ('lr', lr), ('li', li),
                         ('re', re), ('im', im), ('tr', tr)):
            defs.append('def %s_%s : Grid := %s\n' % (lab, n, box(val)))
        defs.append('def p0_%s : List Grid := [%s]\ndef p1_%s : List Grid := [%s]\n'
                    % (n, ', '.join(box(q[0]) for q in p), n, ', '.join(box(q[1]) for q in p)))
        N = SHIFT
        thms.append(f"""theorem yEq_{n} : y_{n} = halfG {j} := by decide +kernel
theorem z0Eq_{n} : z0_{n} = h0 y_{n} {N} := by decide +kernel
theorem z1Eq_{n} : z1_{n} = h1 y_{n} {N} := by decide +kernel
theorem u0Eq_{n} : u0_{n} = ht y_{n} {N} := by decide +kernel
theorem u1Eq_{n} : u1_{n} = plus (gmul z0_{n} z1_{n}) (gmul z1_{n} z0_{n}) := by decide +kernel
theorem pows_{n} : powOk u0_{n} u1_{n} p0_{n} p1_{n} = true := by decide +kernel
theorem reEq_{n} : re_{n} = minus (minus (minus lr_{n} (gdiv z0_{n} (point 2))) (dotG bg p0_{n}))
    (gsum (h0 y_{n}) {N}) := by decide +kernel
theorem imEq_{n} : im_{n} = minus (minus (minus li_{n} (gdiv z1_{n} (point 2))) (dotG bg p1_{n}))
    (gsum (h1 y_{n}) {N}) := by decide +kernel
theorem trEq_{n} : tr_{n} = plus (plus (plus z0_{n} (gdiv u0_{n} (point 2)))
    (dotG bb (List.zipWith (fun a b => minus (gmul a z0_{n}) (gmul b z1_{n})) p0_{n} p1_{n})))
    (gsum (ht y_{n}) {N}) := by decide +kernel
""")
    case(name, ''.join(defs), ''.join(thms), len(js), 'frequency')


psi_case('psi_4freq', [1, 85, 700, 2048])

(out / 'cases.json').write_text(json.dumps(cases, indent=1))
if '--generate-only' in sys.argv:
    print({n: (out / (n + '.lean')).stat().st_size for n in cases})
    sys.exit(0)


def compile_(path):
    t = time.time()
    r = subprocess.run(['/usr/bin/time', '-f', 'MAXRSS %M', 'timeout', '420', 'lean', str(path)],
                       capture_output=True, text=True)
    secs = time.time() - t
    rss = [int(l.split()[1]) for l in r.stderr.splitlines() if l.startswith('MAXRSS')]
    return dict(seconds=round(secs, 2), peak_mb=rss[-1] // 1024 if rss else None, exit=r.returncode,
                messages=(r.stdout + r.stderr)[:1500])


results = {}
for name, info in cases.items():
    full, data = compile_(out / (name + '.lean')), compile_(out / (name + '_data.lean'))
    results[name] = dict(info, full=full, data_only=data,
                         kernel_seconds=round(full['seconds'] - data['seconds'], 2),
                         bytes=(out / (name + '.lean')).stat().st_size)
    print(name, 'exit', full['exit'], 'full', full['seconds'], 'data', data['seconds'],
          'peakMB', full['peak_mb'], full['messages'].replace('\n', ' | ')[:300], flush=True)
    (out / 'results.json').write_text(json.dumps(results, indent=1))
print('RESULTS_JSON ' + json.dumps({n: {k: (v if k not in ('full', 'data_only') else {a: b for a, b in v.items() if a != 'messages'})
                                       for k, v in r.items()} for n, r in results.items()}))
