"""R5.7c (part 1): Arb (python-flint) ball evaluation of BN's complete signed Neumann energy on the pole-null
extension lifts, checked entry by entry for containment in the archived 10^-110 directed intervals that BO's lifts and
energy congruence consume. Rigorous redo of R5.6r (which used 140-digit mpmath, a floating test). Same closed form as
custody/w02-int/r57b-arb-row-containment/derivation.md sections 2-4 with both arguments lifts; shares no code with
bn_energy.py. PASS if every Arb ball lies inside its archived interval.
Usage: python w02_r57c_arb_bn_energy.py OUTDIR even|odd [control]   control in log2pi, no_image (must FAIL)
"""
import hashlib, io, json, sys, zipfile, time
from pathlib import Path
import numpy as np
import flint
from flint import arb, acb, ctx
root = Path.cwd(); base = root / 'custody/w02-int'; parts = root / 'custody/T1D-archives/parts'
out = Path(sys.argv[1]).resolve(); out.mkdir(parents=True, exist_ok=True); par = sys.argv[2]; assert par in ('even', 'odd'); p = int(par == 'odd')
CONTROL = sys.argv[3] if len(sys.argv) > 3 else None; assert CONTROL in (None, 'log2pi', 'no_image')
PREC = 640; ctx.prec = PREC
res = {'status': 'INCOMPLETE', 'parity': par, 'control': CONTROL, 'scope': 'BN signed Neumann energy intervals vs Arb balls',
       'grade': 'rigorous ball arithmetic (python-flint ' + flint.__version__ + ', ' + str(PREC) + ' bits); closed form on paper (R5.7b derivation), not Lean',
       'promotion': 'WITHHELD', 'standing_conditional_index': 202}
def save(): (out / 'result.json').write_text(json.dumps(res, indent=2) + '\n')
sha = lambda b: hashlib.sha256(b).hexdigest()
save()
try:
    audit = json.loads((base / 'r54d2-archive-audit/result.json').read_text())
    apin = audit['archives']['BN']['sha256']; assert apin == 'bbacffd4300d895415b7506d69bd51cbc8437e6017b2851e2f62879ee35b3d5a'
    epin = {x['name']: x['sha256'] for x in audit['upstream_manifests']['BN/cr_int_t1d_bn/bn_sha256.txt']['same_archive']}
    raw = b''.join(q.read_bytes() for q in sorted((parts / 'CR-INT-T1D-BN-reproducibility.zip').glob('part-*.bin'))); assert sha(raw) == apin
    z = zipfile.ZipFile(io.BytesIO(raw)); name = f'{par}_extension_energy.npz'; eb = z.read('cr_int_t1d_bn/' + name); assert sha(eb) == epin[name]
    f = np.load(io.BytesIO(eb), allow_pickle=False)
    D = int(str(f['scale'])); idx = [int(x) for x in f['indices']]; ns = [p] + idx; Nn = len(ns); M = Nn - 1
    assert all(n % 2 == p and n > p for n in idx)
    lo = [[int(a) for a in row] for row in f['lo']]; hi = [[int(a) for a in row] for row in f['hi']]
    t0 = time.time(); pi = arb.pi(); logpi = (2 * pi).log() if CONTROL == 'log2pi' else pi.log()
    pp = {}
    for q in range(2, 55):
        if all(q % t for t in range(2, int(q ** .5) + 1)):
            k = q
            while k <= 54: pp[k] = q; k *= q
    assert len(pp) == 24 and max(pp) == 53
    PR = [(arb(q).log() / arb(k).sqrt(), arb(k).log()) for k, q in sorted(pp.items())]
    w = [pi * n / 4 for n in ns]
    Dv = []; DG = []
    for n, x in zip(ns, w):
        zz = acb(arb(1) / 4, x / 2); ps = zz.digamma(); p1 = zz.polygamma(1).real; Mn = 4 if n == 0 else 2
        if n == 0:
            Dv.append(arb(0)); DG.append(Mn * (ps.real - logpi) + p1 / 2 - sum((aq * 2 * (4 - s) for aq, s in PR), arb(0)))
        else:
            Dv.append(x * ps.imag / 2 + x * sum((aq * (x * s).sin() for aq, s in PR), arb(0)))
            DG.append(Mn * (ps.real - logpi) + ps.imag / (2 * x) + p1 / 4 - sum((aq * ((4 - s) * (x * s).cos() - (x * s).sin() / x) for aq, s in PR), arb(0)))
    c32 = 32 / (pi * pi)
    def Q(i, j):
        return DG[i] if i == j else c32 * (Dv[i] - Dv[j]) / ((ns[i] - ns[j]) * (ns[i] + ns[j]))
    rr = [(arb(1) / 4 + w[0] ** 2) / (arb(1) / 4 + w[i] ** 2) for i in range(1, Nn)]
    K = 0 if CONTROL == 'no_image' else 60
    tail = 4 * arb(-2 * (4 * K + 5)).exp() / (1 - arb(-8).exp()); TAIL = arb(0, tail.upper())
    IMG = []
    for k in range(1, K + 1):
        a = arb(4 * k + 1) / 2; c = (-1) ** (p + 1) * 2 * a * a * (-4 * a).exp()
        IMG.append((c, [1 / (a * a + w[i + 1] ** 2) - rr[i] / (a * a + w[0] ** 2) for i in range(M)]))
    inside = 0; total = 0; mnfrac = None; maxrad = arb(0); worst = None
    for i in range(M):
        for j in range(i + 1):
            v = Q(i + 1, j + 1) - rr[i] * Q(0, j + 1) - rr[j] * Q(i + 1, 0) + rr[i] * rr[j] * Q(0, 0)
            v += sum((c * tt[i] * tt[j] for c, tt in IMG), arb(0)) + TAIL
            vs = v * D; L = arb(lo[i][j]); H = arb(hi[i][j]); total += 1
            if bool(vs > L) and bool(vs < H):
                inside += 1
                fr = float(((vs - L).lower().min((H - vs).lower()) / (H - L)).lower()) if hasattr(arb, 'min') else None
                if fr is not None: mnfrac = fr if mnfrac is None else min(mnfrac, fr)
            if v.rad() > maxrad: maxrad = arb(v.rad())
    res['comparison'] = {'lifts': M, 'entries_checked': total, 'balls_inside_archived_intervals': inside, 'min_margin_fraction_lower': mnfrac,
                         'max_ball_radius': float(maxrad.upper()), 'archived_scale_digits': len(str(D)) - 1, 'image_terms': K,
                         'image_tail_bound': float(tail.upper()), 'seconds': round(time.time() - t0, 1)}
    save()
    if CONTROL is not None:
        assert inside < total // 10, 'negative control landed inside'
        res['status'] = 'CONTROL_FAILS_AS_REQUIRED'; save()
    else:
        assert inside == total
        res['status'] = 'PASS_BN_ENERGY_INTERVALS_CONTAIN_ARB_BALLS'
        res['remaining'] = ['closed form is a paper derivation (R5.7b), not Lean', 'independent audit pending']
        save()
    print(par, res['status'], inside, total, flush=True)
except Exception as ex:
    res.update(status='FAILED', error=repr(ex)); save(); raise
