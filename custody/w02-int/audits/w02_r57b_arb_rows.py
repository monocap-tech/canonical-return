"""R5.7b: independent Arb (python-flint) evaluation of every finite-head action row against the frozen action.

For each parity, rebuilds the exact inputs of R4.45b (frozen action Y, its block error budgets, the union lift
support and the exact coefficient matrix, all pinned by the same hashes), then evaluates every row
q0(e_m/sqrt(M_m), v_i), v_i = e_{n_i} - r_i e_p, from the closed form of
custody/w02-int/r57b-arb-row-containment/derivation.md with Arb balls (digamma, trigamma, sin, cos, log and pi
from Arb; no bn_energy.py, no bq_action.py). It multiplies by the exact coefficients in Arb and bounds, for each
column block, the Frobenius distance to the frozen centers. PASS if every block's distance plus the coefficient
error term is at most that block's original finite_error budget.

Usage: python w02_r57b_arb_rows.py OUTDIR even|odd [ROWSTART:ROWSTOP]
Grade: rigorous ball arithmetic for the evaluation; inherits the derivation (pen-and-paper, not Lean) and the
pinned inputs. No promotion; standing conditional index <=202.
"""
import hashlib, io, json, sys, subprocess, time
from pathlib import Path
from fractions import Fraction as F
from math import isqrt, lcm
import numpy as np
import flint
from flint import arb, acb, arb_mat, ctx

sys.set_int_max_str_digits(0)
root = Path.cwd(); out = Path(sys.argv[1]).resolve(); p = sys.argv[2]; assert p in ('even', 'odd')
part = sys.argv[3] if len(sys.argv) > 3 else 'all'
out.mkdir(parents=True, exist_ok=True)
PREC = 192; ctx.prec = PREC
# Negative controls (must FAIL): wrong archimedean constant, halved primes, dropped image series.
CONTROL = sys.argv[4] if len(sys.argv) > 4 else None; assert CONTROL in (None, 'log2pi', 'primes_half', 'no_image')
N = 16384 if p == 'even' else 65536
sha = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
git = lambda ref, path: subprocess.check_output(['git', 'show', ref + ':' + path])
def npz(b):
    with np.load(io.BytesIO(b), allow_pickle=False) as q: return {k: q[k] for k in q.files}
rat = lambda a: F(str(a))
obj = lambda a: np.vectorize(int, otypes=[object])(a)
def check(raw, h):
    assert sha(raw) == h; return raw
r = {'status': 'INCOMPLETE', 'parity': p, 'control': CONTROL, 'cutoff': N, 'promotion': 'WITHHELD', 'standing_conditional_index': 202,
     'scope': 'independent Arb evaluation of every finite-head action row (closed form) against the frozen action',
     'grade': 'rigorous ball arithmetic (python-flint ' + flint.__version__ + ', ' + str(PREC) + ' bits); derivation on paper, not Lean',
     'blocks': []}
def save(): (out / 'result.json').write_text(json.dumps(r, indent=2) + '\n')
save()
try:
    # ---- Inputs: identical assembly and pins to w02_r445b_finite_action.py ----
    bo_raw = b''.join(q.read_bytes() for q in sorted((root / 'custody/T1D-archives/parts/CR-INT-T1D-BO-reproducibility.zip').glob('part-*.bin')))
    assert sha(bo_raw) == 'de9ed042d12afda71513b8110d0cf10cab84451e20aa4e7546d9dde2dfb54fb4'
    import zipfile
    z = zipfile.ZipFile(io.BytesIO(bo_raw)); pref = 'cr_int_t1d_bo/'
    if p == 'even':
        ref = '3a3b96344b7f63c4996e7d31e52c193f31ee02dd'; path = 'custody/w02-int/r421-even-energy/'
        er = json.loads(git(ref, path + 'result.json')); assert er['status'] == 'PASS_ATTACHMENT'
        a = npz(check(git(ref, path + 'expanded-action.npz'), er['action_sha256']))
        Y = a['Y']; ms = a['indices']; d = 121
        assert Y.shape == (8193, 249) and int(a['scale']) == 10**12
        assert np.array_equal(a['blocks'], [[0, 121], [121, 169], [169, 185], [185, 201], [201, 217], [217, 233], [233, 249]])
        bounds = [(int(lo), int(hi), rat(t)) for (lo, hi), t in zip(a['blocks'], a['finite_error'])]
        merged = npz(check(git(ref, path + 'even_merged_corrector.npz'), 'b0d7c5dd087297428d0c6f07cfddbc030601ce45e0e76f057a1c988429ca875b'))
    else:
        ref = '07bf6e185d81561bea8502e33b3773519b3b8f0e'
        def stage(st, pin):
            path = 'custody/' + st + '/generated/'; m = git(ref, path + 'sha256.txt'); assert blob(m) == pin
            h = {n.removeprefix('./'): v for v, n in (l.split(maxsplit=1) for l in m.decode().splitlines())}
            return lambda n: check(git(ref, path + n), h[n])
        eg = stage('eg', '06805c7f3bb20286f42ef00627937990cb9bf308')
        en = stage('en', 'd84732c72265bfa30f86463f8108c9e39f62880e')
        eh = json.loads(eg('extension.json')); ext = json.loads(en('extension.json'))
        assert ext['cutoff'] == 65536 and ext['physical_columns'] == 368 and ext['physical_blocks'][:-1] == eh['physical_blocks']
        ms = np.arange(1, 65536, 2); head = npz(eg('odd_head_full.npz')); proj = npz(en('merged/odd_combined_projection.npz'))
        assert np.array_equal(head['indices'], ms) and head['Y'].shape == (32768, 119)
        assert proj['Y'].shape == (8192, 487) and np.array_equal(proj['Y'][:, :119], head['Y'][:8192])
        def chunks(load, entries, pre, width):
            arr = []; ii = []
            for c in entries:
                lo, hi = c['lo'], c['hi']; a = npz(load(f'{pre}odd_U_{lo}_{hi}.npz')); j = np.arange(lo, hi + 1, 2)
                assert np.array_equal(a['indices'], j) and a['Y'].shape == (len(j), width) and int(a['scale']) == 10**12
                arr.append(a['Y']); ii.extend(j.tolist())
            return np.vstack(arr), np.array(ii)
        old, i = chunks(eg, eh['new_chunks'], '', 352); assert np.array_equal(i, ms[8192:])
        new, i = chunks(en, ext['new_chunks'], 'new/', 16); assert np.array_equal(i, ms) and np.array_equal(new[:8192], proj['Y'][:, 471:])
        Y = np.column_stack([head['Y'], np.vstack([proj['Y'][:, 119:471], old]), new]); del old, new
        refs = {1: ('bdeab62ca70948e9d53e16b3cca720241fa442e6', '646bfecf2d57ec57ba4c5d8b668b0cd336ad7b59'), 16385: ('503de659a7c1a55d9dd988006d8b93edbca41aec', '7aaec2b7480f78c838b14bf66d32b1dcbcf19227'), 32769: ('2fd0f354191214d9925057e6177caca4a144afa7', '1d49d6bbab99eb47c02f07f14d6fcb4cb983ff16'), 49153: ('94fa653323a6750135217f943dbccb33a2b4c02e', 'd2f3bc09e8eff4ac152f5df50c65ec765e4246ab')}
        kr = []; ke = F(0)
        for lo, (commit, pin) in refs.items():
            path = f'custody/w02-int/kernel-action/{lo}/'; raw = git(commit, path + 'result.json'); assert blob(raw) == pin
            krec = json.loads(raw); assert krec['status'] == 'PASS'
            k = npz(check(git(commit, path + f"odd_U_{lo}_{krec['hi']}.npz"), krec['action']['sha256']))
            assert np.array_equal(k['indices'], np.arange(lo, krec['hi'] + 1, 2)) and int(k['scale']) == 10**12 and k['Y'].shape == (8192, 16)
            kr.append(k['Y']); ke += F(krec['action']['finite_action_error'])
        Y = np.column_stack([Y, np.vstack(kr)]); d = 119
        assert Y.shape == (32768, 503) and sha(np.ascontiguousarray(Y, dtype='<i8').tobytes()) == '1f651dc8f79bf35dff06bd201a73143ef2cf8d8712fe66de5a007adfce40ef2f'
        bounds = [(0, d, F(ext['head_error']))] + [(d + x['lo'], d + x['hi'], F(x['finite_error'])) for x in ext['physical_blocks']] + [(487, 503, ke)]
        merged = npz(check(en('merged/odd_merged_corrector.npz'), '9558261d14698861a6681c8f432c717f0496de898fd312ce8020f59b466c1284'))
    assert Y.dtype == np.int64 and np.array_equal(ms, np.arange(int(p == 'odd'), N + 1, 2))
    assert bounds[0][0] == 0 and bounds[-1][1] == Y.shape[1] and all(x[1] == y[0] for x, y in zip(bounds, bounds[1:]))
    nr = z.read(pref + p + '_normalization.npz'); jr = z.read(pref + p + '_joint.npz')
    assert sha(nr) == ('387c5cb78c3a0f4ed93712f937a8131bb70473ef079a86ac95b2e4d5ff016adb' if p == 'even' else 'e85263de1ccc4ae6d6e3dc8cbcea03850e628c23bbc2070e412b4a7eaf8e6953')
    headc = npz(nr); joint = npz(jr)
    ids = np.asarray(merged['indices']); ix = {int(v): i for i, v in enumerate(ids)}; assert len(ix) == len(ids)
    banks = [(joint['indices'], headc, 0, d), (ids, merged, d, d + merged['coefficient'].shape[1])]
    if p == 'odd':
        raw = git('121e6d329e2d4ca623b57eb7cacf1fc510e7e996', 'custody/w02-int/kernel-pilot/odd_kernel_corrector.npz')
        assert blob(raw) == '3e57b83839176ed9b7ee3f4d313199295e202ded'
        kk = npz(raw); banks.append((kk['indices'], kk, 487, 503))
    scales = [int(a['coefficient_scale']) for _, a, _, _ in banks]; assert all(v > 0 for v in scales)
    CS = lcm(*scales)
    Cmat = np.zeros((len(ids), Y.shape[1]), dtype=object); ec = F(0)
    for (indices, a, lo, hi), scale in zip(banks, scales):
        rows = [ix[int(v)] for v in indices]; c = obj(a['coefficient'])
        assert c.shape == (len(rows), hi - lo) and len(set(rows)) == len(rows)
        Cmat[rows, lo:hi] = c * (CS // scale); assert np.array_equal(Cmat[rows, lo:hi] * scale, c * CS)
        assert rat(a['coefficient_error']) >= 0; ec += rat(a['coefficient_error'])
    frozen_sha = sha(np.ascontiguousarray(Y, dtype='<i8').tobytes())
    r.update(status='INPUT_PASS', rows_total=len(ms), columns=Y.shape[1], support=len(ids), coefficient_error_upper=float(ec)*(1+1e-12),
             frozen_action_sha256=frozen_sha, common_coefficient_scale_digits=len(str(CS)))
    save(); print('inputs PASS', p, Y.shape, 'support', len(ids), flush=True)

    # ---- Independent closed-form evaluation in Arb ----
    P = int(p == 'odd'); pi = arb.pi(); logpi = pi.log()
    w = lambda n: pi * n / 4
    pp = {}
    for q in range(2, 55):
        if all(q % t for t in range(2, isqrt(q) + 1)):
            k = q
            while k <= 54: pp[k] = q; k *= q
    assert len(pp) == 24 and max(pp) == 53 and 53 < 54.59  # e^4 > 54.59, so every shift s = log k < 4
    PR = [(arb(q).log() / arb(k).sqrt() / (2 if CONTROL == 'primes_half' else 1), arb(k).log()) for k, q in sorted(pp.items())]
    if CONTROL == 'log2pi': logpi = (2 * pi).log()
    ids_l = [int(v) for v in ids]
    assert all(n % 2 == P and n > P for n in ids_l)  # same parity, so 0 < r_i < 1
    rr = {n: (arb(1) / 4 + w(P) ** 2) / (arb(1) / 4 + w(n) ** 2) for n in ids_l}
    def Dval(n):
        if n == 0: return arb(0)
        wn = w(n); im = acb(arb(1) / 4, wn / 2).digamma().imag
        return wn * im / 2 + wn * sum((aq * (wn * s).sin() for aq, s in PR), arb(0))
    def diag(n):
        wn = w(n); zz = acb(arb(1) / 4, wn / 2); ps = zz.digamma(); p1 = zz.polygamma(1).real
        M = 4 if n == 0 else 2
        if n == 0: dd = p1 / 2; pr = sum((aq * 2 * (4 - s) for aq, s in PR), arb(0))
        else: dd = ps.imag / (2 * wn) + p1 / 4; pr = sum((aq * ((4 - s) * (wn * s).cos() - (wn * s).sin() / wn) for aq, s in PR), arb(0))
        return M * (ps.real - logpi) + dd - pr
    K = 0 if CONTROL == 'no_image' else 14  # image terms k=1..K; remainder k>K bounded below
    img_tail = 4 * (arb(-2 * (4 * K + 5))).exp() / (1 - arb(-8).exp())
    TAIL = arb(0, img_tail.upper())  # ball [-tail, tail]
    IMG = []
    for k in range(1, K + 1):
        ak = arb(4 * k + 1) / 2; ck = (-1) ** (P + 1) * 2 * ak * ak * (-4 * ak).exp()
        IMG.append((ak * ak, ck, {n: 1 / (ak * ak + w(n) ** 2) - rr[n] / (ak * ak + w(P) ** 2) for n in ids_l}))
    t0 = time.time()
    need = sorted(set(int(m) for m in ms) | set(ids_l) | {P})
    D = {n: Dval(n) for n in need}
    DG = {n: diag(n) for n in set(ids_l) | {P}}
    print('scalars', len(D), 'diagonals', len(DG), round(time.time() - t0, 1), 's', flush=True)
    c32 = 32 / (pi * pi)
    def E(m, n):
        return DG[n] if m == n else c32 * (D[m] - D[n]) / ((m - n) * (m + n))
    # Exact coefficient matrix as Arb balls (C/CS); entrywise error <= 2^-PREC relative.
    Carb = arb_mat(len(ids_l), Y.shape[1], [arb(int(v)) / CS for v in Cmat.flat])
    if part == 'all': start, stop = 0, len(ms)
    else: start, stop = map(int, part.split(':'))
    acc = [arb(0) for _ in bounds]; normA2 = arb(0); maxdev = 0.0; maxrad = 0.0; CH = 1024
    for c0 in range(start, stop, CH):
        rows_m = [int(m) for m in ms[c0:min(c0 + CH, stop)]]; ent = []
        for m in rows_m:
            M = 4 if m == 0 else 2; sM = arb(M).sqrt(); wm2 = w(m) ** 2; Em_p = E(m, P)
            left = [ck / (a2 + wm2) for a2, ck, _ in IMG]
            for n in ids_l:
                img = sum((l * t[n] for l, (_, _, t) in zip(left, IMG)), arb(0))
                v = E(m, n) - rr[n] * Em_p + img + TAIL
                ent.append(v / sM)
        A = arb_mat(len(rows_m), len(ids_l), ent)
        for v in ent: normA2 += v * v
        Pm = A * Carb
        Yf = Y[c0:c0 + len(rows_m)]
        for j, (lo, hi, _) in enumerate(bounds):
            s = arb(0)
            for i in range(len(rows_m)):
                for c in range(lo, hi):
                    dv = Pm[i, c] - arb(int(Yf[i, c])) / 10**12
                    u = arb(dv.abs_upper()); s += u * u  # upper bound of |true - frozen|, squared
                    md = abs(float(dv.mid())); rd = float(dv.rad())
                    if md > maxdev: maxdev = md
                    if rd > maxrad: maxrad = rd
            acc[j] += s
        print(p, 'rows through m =', rows_m[-1], round(time.time() - t0, 1), 's', flush=True)
    normA = normA2.sqrt()
    coef_term = normA * arb(ec.numerator) / ec.denominator
    allpass = True
    for (lo, hi, orig), s in zip(bounds, acc):
        dist = arb(s.upper()).sqrt()
        tot = arb((dist + coef_term).upper())
        frac = orig * F(stop - start, len(ms))  # shards: budget allocated by rows, as R4.45b
        allow = arb(frac.numerator) / frac.denominator
        ok = bool(arb(tot.upper()) < arb(allow.lower()))
        allpass &= ok
        r['blocks'].append({'lo': lo, 'hi': hi, 'frobenius_distance_upper': float(dist.upper()), 'coefficient_term_upper': float(coef_term.upper()),
                            'total_upper': float(tot.upper()), 'original_budget': float(orig), 'budget_used_for_test': float(allow.lower()),
                            'ratio_upper': float((tot / allow).upper()), 'pass': ok})
    r.update(row_start=start, row_stop=stop, rows_checked=stop - start, m_first=int(ms[start]), m_last=int(ms[stop - 1]),
             entries_checked=(stop - start) * Y.shape[1], action_entries_evaluated=(stop - start) * len(ids_l),
             max_abs_center_deviation=maxdev, max_ball_radius=maxrad, action_frobenius_upper=float(normA.upper()),
             image_terms=K, image_tail_bound=float(img_tail.upper()), seconds=round(time.time() - t0, 1))
    save()
    assert allpass, 'block budget exceeded'
    assert CONTROL is None, 'negative control unexpectedly passed'
    r['status'] = 'PASS_ARB_ROWS_WITHIN_FROZEN_BUDGETS' if part == 'all' else 'PASS_ARB_ROWS_SHARD'
    r['remaining'] = ['derivation is on paper (not Lean)', 'rows beyond the cutoff are the tail lemma (R5.6t), not checked here',
                      'scalar re-dos (R5.6p/r/t/w constants) in Arb are separate', 'independent audit pending']
    save(); print('PASS', p, start, stop, flush=True)
except Exception as exc:
    import traceback
    r.update(status='FAILED', error=repr(exc), traceback=traceback.format_exc()); save(); raise
