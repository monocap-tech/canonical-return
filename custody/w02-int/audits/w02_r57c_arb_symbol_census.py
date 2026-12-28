"""R5.7c (part 2): Arb (python-flint) census of the Weil circle symbol d_j against the literal AW/AQ/AS source arrays.
Rigorous redo of R5.6p section 3 and of the symbol part of R5.6w (both floating). For the twisted parity-circle label j
(frequency j pi/8), d_j = Re psi(1/4 + i j pi/16) - log pi - (2/5) a_j - (3/5)(399/50), a_j = 2 sum_n kappa_n cos(j pi log n/8),
kappa_n = log p/sqrt n over the 24 prime powers n <= 53, t = 1/2. Checks, every value an Arb ball:
  AW: for every j < 1024, aw_j/1e8 <= d_j;
  AQ: for every listed deficit label, t(1 - b_j) <= d_j (b_j >= (t - d_j)/t);
  AS: for every listed surplus label, d_j > t and t/(1 - alpha_j) <= d_j (alpha_j <= 1 - t/d_j);
  completeness: every unlisted label 1024 <= j < N = 56,000,000 has d_j > t;
  beyond N: Re psi(1/4+iy) increases in y (each series term does), so d_j >= Re psi(1/4 + i N pi/16) - log pi
  - (2/5) 2 sum kappa_n - (3/5)(399/50) > t, checked in Arb.
Usage: python w02_r57c_arb_symbol_census.py OUTDIR [workers] [control]   control 'teeth' flips -(2/5)a_j to +(2/5)a_j (must FAIL)
"""
import hashlib, json, sys, os, zipfile, tempfile, time
from pathlib import Path
from multiprocessing import get_context
import numpy as np
import flint
from flint import arb, acb, ctx
root = Path.cwd(); base = root / 'custody/w02-int'; parts = root / 'custody/T1D-archives/parts'
out = Path(sys.argv[1]).resolve(); out.mkdir(parents=True, exist_ok=True)
WORKERS = int(sys.argv[2]) if len(sys.argv) > 2 else 4
CONTROL = sys.argv[3] if len(sys.argv) > 3 else None; assert CONTROL in (None, 'teeth')
PREC = 96; ctx.prec = PREC; N = 56_000_000; Wsc = 10**8
r = {'status': 'INCOMPLETE', 'control': CONTROL, 'scope': 'Weil circle symbol d_j vs AW/AQ/AS source arrays, complete census',
     'grade': 'rigorous ball arithmetic (python-flint ' + flint.__version__ + ', ' + str(PREC) + ' bits)', 'promotion': 'WITHHELD', 'standing_conditional_index': 202}
def save(): (out / 'result.json').write_text(json.dumps(r, indent=2) + '\n')
sha = lambda b: hashlib.sha256(b).hexdigest()
LP = [(2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3),(11,11),(13,13),(16,2),(17,17),(19,19),(23,23),(25,5),(27,3),(29,29),(31,31),(32,2),(37,37),(41,41),(43,43),(47,47),(49,7),(53,53)]
SIGN = 1 if CONTROL == 'teeth' else -1
def consts():
    pi = arb.pi()
    return pi, pi.log(), [(arb(q).log() / arb(n).sqrt(), pi * arb(n).log() / 8) for n, q in LP], arb(1) / 2, arb(399) / 50
def dval(j, C):
    pi, logpi, K, t, lam = C
    a = 2 * sum((kn * (j * th).cos() for kn, th in K), arb(0))
    return acb(arb(1) / 4, pi * j / 16).digamma().real - logpi + SIGN * 2 * a / 5 - 3 * lam / 5
LISTED = None
def census(job):
    par, s, e = job; ctx.prec = PREC; C = consts(); t = C[3]
    mn = None; mj = None; cnt = 0; bad = []
    for j in range(s, e, 2):
        if LISTED[j]: continue
        v = dval(j, C); cnt += 1
        lv = v.lower()
        if mn is None or lv < mn: mn = lv; mj = j
        if not bool(v > t): bad.append(j)
    return par, s, e, cnt, float(mn) if mn is not None else None, mj, bad[:20], len(bad)
save()
try:
    lineage = json.loads((base / 'r54d4c1-metric-lineage/result.json').read_text()); pin = lineage['archives']['BD']['sha256']
    assert pin == '0fdff945137c129a2b6ef3d57881c56a6d87ba2ceaab45165d33c8dadb16b1e3'
    man = json.loads((base / 'r434-bk-replay-preflight/result.json').read_text())['parities']
    work = Path(tempfile.mkdtemp()); zp = work / 'BD.zip'
    with zp.open('wb') as fh:
        for q in sorted((parts / 'CR-INT-T1D-BD-reproducibility.zip').glob('part-*.bin')): fh.write(q.read_bytes())
    assert sha(zp.read_bytes()) == pin
    arrays = {}
    with zipfile.ZipFile(zp) as z:
        for name in ('aq_deficits.npz', 'as_surplus.npz', 'aw_low_bounds.npz', 'am_prime.py'):
            b = z.read(name); (work / name).write_bytes(b)
            if name.endswith('.npz'):
                for par in ('even', 'odd'): assert sha(b) == man[par]['manifest'][name]['sha256'], (name, par)
                arrays[name] = np.load(work / name, allow_pickle=False)
    sys.path.insert(0, str(work)); import am_prime
    assert sorted(am_prime.pp.items()) == LP
    C = consts(); pi, logpi, K, t, lam = C; t0 = time.time()
    # AW low floors
    aw = arrays['aw_low_bounds.npz']['d']; assert aw.shape == (1024,)
    gl = None; gh = None; awbad = []
    for j in range(1024):
        g = dval(j, C) - arb(int(aw[j])) / Wsc
        if not bool(g >= 0): awbad.append(j)
        gl = g.lower() if gl is None else gl.min(g.lower()); gh = g.upper() if gh is None else gh.max(g.upper())
    r['aw'] = {'labels': 1024, 'failures': len(awbad), 'gap_lower': float(gl), 'gap_upper': float(gh)}; save()
    aq, as_ = arrays['aq_deficits.npz'], arrays['as_surplus.npz']
    listed = np.zeros(N, bool)
    for par in (0, 1):
        jd = aq[f'j{par}']; b = aq[f'b{par}']; js = as_[f'j{par}']; al = as_[f'a{par}']
        assert np.all(jd % 2 == par) and np.all(js % 2 == par) and np.all(jd >= 1024) and np.all(js >= 1024) and np.all(jd < N) and np.all(js < N)
        listed[jd] = True; listed[js] = True
        g1l = None; g1h = None; f1 = 0
        for j, bj in zip(jd.tolist(), b.tolist()):
            g = dval(j, C) - t * (1 - arb(int(bj)) / Wsc)
            if not bool(g >= 0): f1 += 1
            g1l = g.lower() if g1l is None else g1l.min(g.lower()); g1h = g.upper() if g1h is None else g1h.max(g.upper())
        g2l = None; g2h = None; f2 = 0
        for j, aj in zip(js.tolist(), al.tolist()):
            dv = dval(j, C); g = dv - t / (1 - arb(int(aj)) / Wsc)
            if not (bool(g >= 0) and bool(dv > t) and 0 < int(aj) < Wsc): f2 += 1
            g2l = g.lower() if g2l is None else g2l.min(g.lower()); g2h = g.upper() if g2h is None else g2h.max(g.upper())
        r[('even', 'odd')[par]] = {'deficits': len(jd), 'deficit_failures': f1, 'deficit_gap': [float(g1l), float(g1h)],
                                   'surpluses': len(js), 'surplus_failures': f2, 'surplus_gap': [float(g2l), float(g2h)]}
        save()
    print('listed checks', round(time.time() - t0, 1), 's', r['aw'], r['even'], r['odd'], flush=True)
    if CONTROL == 'teeth':
        nf = r['aw']['failures'] + r['even']['deficit_failures'] + r['odd']['deficit_failures'] + r['even']['surplus_failures'] + r['odd']['surplus_failures']
        r['listed_failures_total'] = nf; save()
        assert nf > 0, 'teeth control did not break the dictionary bound'
        r['status'] = 'CONTROL_FAILS_AS_REQUIRED'; save(); print(r['status'], nf); sys.exit(0)
    # beyond N
    beyond = acb(arb(1) / 4, pi * N / 16).digamma().real - logpi - 2 * 2 * sum((kn for kn, _ in K), arb(0)) / 5 - 3 * lam / 5
    r['beyond_N'] = {'N': N, 'd_lower_bound': float(beyond.lower()), 'pass': bool(beyond > t)}; save()
    # complete census of unlisted labels
    LISTED = listed
    step = 400_000; jobs = [(par, s, min(N, s + step)) for par in (0, 1) for s in range(1024 + par, N, step)]
    jobs = [(par, s if (s - par) % 2 == 0 else s + 1, e) for par, s, e in jobs]
    tot = {0: [0, None, None, 0, []], 1: [0, None, None, 0, []]}
    with get_context('fork').Pool(WORKERS) as pool:
        for k, (par, s, e, cnt, mn, mj, bad, nb) in enumerate(pool.imap_unordered(census, jobs)):
            T = tot[par]; T[0] += cnt; T[3] += nb; T[4] += bad
            if mn is not None and (T[1] is None or mn < T[1]): T[1] = mn; T[2] = mj
            if k % 20 == 0: print('census', k, '/', len(jobs), round(time.time() - t0, 1), 's', flush=True)
    for par in (0, 1):
        T = tot[par]; r[('even', 'odd')[par]].update(unlisted_checked=T[0], unlisted_min_d_lower=T[1], unlisted_min_at_j=T[2], unlisted_failures=T[3], unlisted_failure_examples=T[4][:20])
    r['seconds'] = round(time.time() - t0, 1); save()
    ok = (r['aw']['failures'] == 0 and r['beyond_N']['pass'] and all(r[x]['deficit_failures'] == 0 and r[x]['surplus_failures'] == 0 and r[x]['unlisted_failures'] == 0 for x in ('even', 'odd')))
    assert ok, 'census failure'
    r['status'] = 'PASS_SYMBOL_CENSUS_MATCHES_SOURCE_ARRAYS'
    r['remaining'] = ['the hybrid comparator itself (AP/AQ/AS) stays a named hypothesis', 'independent audit pending']
    save(); print(r['status'], flush=True)
except SystemExit: raise
except Exception as ex:
    r.update(status='FAILED', error=repr(ex)); save(); raise
