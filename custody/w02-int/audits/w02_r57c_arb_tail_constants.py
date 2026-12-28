"""R5.7c (part 3): Arb (python-flint) recomputation of the structured-tail lemma constants for every R4.45 tail record.
Rigorous redo of the scalar part of R5.6t (moment rows m_l, h_l and the coefficient bound A, there at 120-digit mpmath).
For each record (BO head, order r=40; each corrector block, order r=16) the inputs are gathered exactly as
w02_r445_structured_tails.py does and checked against that run's input sha256. From bq_tail.py / bo_tail.py's
definitions, with Arb balls: w_n = n pi/4, r_i = (1/4+w_p^2)/(1/4+w_i^2), d_n = w Im psi(1/4+iw/2)/2 + w sum kappa sin(w log k),
moment rows m = (w/W)^{2l}, h = d m/W + sum_k (-1)^{p+l} e^{-4a_k} (a_k/W)^{2l}/W a_k^2/(a_k^2+w^2) (k=1..39, the rest
bounded by twice the k=40 term after checking the successive ratio <= 1/2 in Arb), row norms ||u C|| + ||u|| eps with
u_i = v_i - r_i v_0, and A = (sqrt M + ||r||)(||C|| + eps). Then tau_N = (N/18)(sum_l (36 m_l W^{2l}/x^{2l+1}
+ 2 h_l W^{2l+1}/x^{2l+2}) + 74 W^{2r} A/x^{2r+1})^2 at x = 3N/4 for the parity's cutoff N.
PASS if, for every record, each Arb upper bound of m_l, h_l, A is at most the archived value and the Arb tau_N is at most
the archived tail_squared. The lemma itself (the expansion constants 36, 2, 74 and the N/18 integration) is not checked.
Usage: python w02_r57c_arb_tail_constants.py OUTDIR even|odd
"""
import hashlib, io, json, sys, subprocess
from pathlib import Path
from fractions import Fraction as F
import numpy as np, zipfile, time
import flint
from flint import arb, acb, ctx, arb_mat
sys.set_int_max_str_digits(0)
root = Path.cwd(); out = Path(sys.argv[1]).resolve(); p = sys.argv[2]; assert p in ('even', 'odd'); out.mkdir(parents=True, exist_ok=True)
P = int(p == 'odd'); N = 16384 if p == 'even' else 65536; PREC = 640; ctx.prec = PREC; Wd = 4096
sha = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
git = lambda ref, path: subprocess.check_output(['git', 'show', ref + ':' + path])
def npz(b):
    with np.load(io.BytesIO(b), allow_pickle=False) as q: return {k: q[k] for k in q.files}
rat = lambda a: F(str(a))
A2 = lambda q: arb(q.numerator) / q.denominator
r = {'status': 'INCOMPLETE', 'parity': p, 'cutoff': N, 'promotion': 'WITHHELD', 'standing_conditional_index': 202, 'records': [],
     'scope': 'structured-tail lemma constants (m_l, h_l, A, tau_N) for every R4.45 record vs archived values',
     'grade': 'rigorous ball arithmetic (python-flint ' + flint.__version__ + ', ' + str(PREC) + ' bits); the lemma itself is not checked'}
def save(): (out / 'result.json').write_text(json.dumps(r, indent=2) + '\n')
save()
try:
    tc = 'd18aa867cc64ca8d2b139c77470af30040cb7e8a' if p == 'even' else '40fec50994b14fe8f6cade6d2eddb334de64af11'
    base45 = f'custody/w02-int/r445-structured-tails/{p}/'
    t45 = json.loads(git(tc, base45 + 'result.json')); assert t45['status'] == 'PASS_ORIGINAL_STRUCTURED_TAILS'
    rec45 = {x['label']: x for x in t45['records']}
    bo_raw = b''.join(q.read_bytes() for q in sorted((root / 'custody/T1D-archives/parts/CR-INT-T1D-BO-reproducibility.zip').glob('part-*.bin')))
    assert sha(bo_raw) == 'de9ed042d12afda71513b8110d0cf10cab84451e20aa4e7546d9dde2dfb54fb4'
    z = zipfile.ZipFile(io.BytesIO(bo_raw)); pref = 'cr_int_t1d_bo/'
    inputs = []  # (label, raw, head?)
    nr = z.read(pref + p + '_normalization.npz'); jr = z.read(pref + p + '_joint.npz')
    inputs.append(('head', nr, True))
    ref = 'da5a565b9d415c027896ee3ac1adacbe489c0d9b' if p == 'even' else '508c36c59cc6155786076bc0dcb9cc383f7c688d'
    path = f'custody/w02-int/r443-initial-correctors/{p}'; ir = json.loads(git(ref, path + '/result.json')); assert ir['status'] == 'PASS_INITIAL_CORRECTOR_REPLAY'
    for item in ir['records']:
        raw = git(ref, f"{path}/{item['stage']}-{item['slot_start']}/corrector-enclosure.npz"); assert sha(raw) == item['enclosure_sha256']
        inputs.append((item['stage'] + '-' + str(item['slot_start']), raw, False))
    rr42 = json.loads((root / 'custody/w02-int/r442-historical-reconciliation/result.json').read_text())
    for item in rr42['records']:
        if item['parity'] != p: continue
        raw = git(item['commit'], item['receipt_path'].rsplit('/', 1)[0] + '/corrector-enclosure.npz'); assert sha(raw) == item['enclosure_sha256']
        inputs.append((item['label'], raw, False))
    ref = 'c1dac4c3566bc4354d69b938572a486638ff2f9d' if p == 'even' else 'c5291a798214e2f4814fca4715f7ab4932b4c6a8'
    path = f'custody/w02-int/r441-corrector-replay/{p}'; fr = json.loads(git(ref, path + '/result.json'))
    raw = git(ref, path + '/corrector-enclosure.npz'); assert sha(raw) == fr['output_sha256']; inputs.append(('final-extension', raw, False))
    if p == 'odd':
        raw = git('121e6d329e2d4ca623b57eb7cacf1fc510e7e996', 'custody/w02-int/kernel-pilot/odd_kernel_corrector.npz'); assert blob(raw) == '3e57b83839176ed9b7ee3f4d313199295e202ded'
        k = npz(raw); k['coefficient_error'] = np.array(fr['kernel']['replayed_radius']); buf = io.BytesIO(); np.savez_compressed(buf, **k)
        inputs.append(('kernel', buf.getvalue(), False))
    assert sorted(l for l, _, _ in inputs) == sorted(rec45), 'record set differs from R4.45'
    for label, raw, _ in inputs: assert sha(raw) == rec45[label]['input_sha256'], label
    print(p, 'inputs PASS', len(inputs), 'records', flush=True)
    pi = arb.pi(); pp = {}
    for q in range(2, 55):
        if all(q % t for t in range(2, int(q ** .5) + 1)):
            kk = q
            while kk <= 54: pp[kk] = q; kk *= q
    assert len(pp) == 24
    PR = [(arb(q).log() / arb(kk).sqrt(), arb(kk).log()) for kk, q in sorted(pp.items())]
    Wa = arb(Wd); x = arb(3 * N) / 4; assert 3 * N // 4 >= 2 * Wd
    aks = [arb(4 * k + 1) / 2 for k in range(1, 40)]; E = [(-4 * a).exp() for a in aks]; a40 = arb(161) / 2; E40 = (-4 * a40).exp()
    t0 = time.time(); allpass = True
    for label, raw, head in inputs:
        a = npz(raw); order = 40 if head else 16
        idx = npz(jr)['indices'] if head else a['indices']
        ns = [P] + [int(v) for v in idx]; Mn = len(ns) - 1
        assert all(n % 2 == P and n > P for n in ns[1:])
        CS = int(a['coefficient_scale']); C = a['coefficient']; ec = A2(rat(a['coefficient_error']))
        Cm = arb_mat(C.shape[0], C.shape[1], [arb(int(v)) / CS for v in C.flat]); assert C.shape[0] == Mn
        nc = sum((Cm[i, j] ** 2 for i in range(C.shape[0]) for j in range(C.shape[1])), arb(0)).sqrt()
        w = [pi * n / 4 for n in ns]; assert all(bool(v < Wa) for v in w)
        rr = [(arb(1) / 4 + w[0] ** 2) / (arb(1) / 4 + v ** 2) for v in w[1:]]
        A = (arb(Mn).sqrt() + sum((t * t for t in rr), arb(0)).sqrt()) * (nc + ec)
        assert bool(((-8 * arb(1)).exp() * ((a40 + 2) / a40) ** (2 * order)) < arb(1) / 2)  # ratio of successive omitted terms
        dd = []
        for n, v in zip(ns, w):
            if n == 0: dd.append(arb(0)); continue
            dd.append(v * acb(arb(1) / 4, v / 2).digamma().imag / 2 + sum((aq * v * (v * s).sin() for aq, s in PR), arb(0)))
        ratk = [[(ak * ak) / (ak * ak + v * v) for v in w] for ak in aks]
        def rowbound(vec):
            u = [vec[i + 1] - rr[i] * vec[0] for i in range(Mn)]
            U = arb_mat(1, Mn, u) * Cm
            return arb((sum((U[0, j] ** 2 for j in range(U.ncols())), arb(0)).sqrt() + sum((t * t for t in u), arb(0)).sqrt() * ec).upper())
        ms = []; hs = []
        for l in range(2, order):
            m = [(v / Wa) ** (2 * l) for v in w]; h = [dv * mv / Wa for dv, mv in zip(dd, m)]
            for ak, ev, rv in zip(aks, E, ratk):
                t = (-1) ** (P + l) * ev * (ak / Wa) ** (2 * l) / Wa; h = [hv + t * y for hv, y in zip(h, rv)]
            err = arb(0, (2 * E40 * (a40 / Wa) ** (2 * l) / Wa).upper()); h = [hv + err for hv in h]
            ms.append(rowbound(m)); hs.append(rowbound(h))
        hd = sum((36 * mm * Wa ** (2 * l) / x ** (2 * l + 1) + 2 * hh * Wa ** (2 * l + 1) / x ** (2 * l + 2) for l, mm, hh in zip(range(2, order), ms, hs)), arb(0))
        rem = 74 * Wa ** (2 * order) * A / x ** (2 * order + 1); tau = arb(N) / 18 * (hd + rem) ** 2
        tz = npz(git(tc, base45 + label + '/tail.npz')); assert sha(git(tc, base45 + label + '/tail.npz')) == rec45[label]['tail_sha256']
        aM = [rat(v) for v in tz['M']]; aH = [rat(v) for v in tz['H']]; aA = rat(tz['A']); atau = rat(rec45[label]['tail_squared'])
        assert int(tz['order']) == order and len(aM) == len(ms)
        okM = all(bool(mv.upper() <= A2(q)) for mv, q in zip(ms, aM)); okH = all(bool(hv.upper() <= A2(q)) for hv, q in zip(hs, aH))
        okA = bool(A.upper() <= A2(aA)); okT = bool(tau.upper() <= A2(atau))
        ok = okM and okH and okA and okT; allpass &= ok
        r['records'].append({'label': label, 'lo': rec45[label]['lo'], 'hi': rec45[label]['hi'], 'order': order, 'lifts': Mn,
            'm_within_archived': okM, 'h_within_archived': okH, 'A_within_archived': okA, 'tau_within_archived': okT,
            'max_ratio_m': max(float((mv / A2(q)).upper()) for mv, q in zip(ms, aM) if q > 0),
            'max_ratio_h': max(float((hv / A2(q)).upper()) for hv, q in zip(hs, aH) if q > 0),
            'A_arb_upper': float(A.upper()), 'A_archived': float(aA), 'tau_arb_upper': float(tau.upper()), 'tau_archived': float(atau),
            'tau_ratio_upper': float((tau / A2(atau)).upper()), 'pass': ok})
        save(); print(p, label, 'tau ratio %.6f' % r['records'][-1]['tau_ratio_upper'], ok, round(time.time() - t0, 1), flush=True)
    assert allpass
    r['status'] = 'PASS_ARB_TAIL_CONSTANTS_WITHIN_ARCHIVED'
    r['remaining'] = ['the tail lemma itself (expansion constants 36, 2, 74; squared-tail integration N/18) is not checked here', 'independent audit pending']
    save(); print(p, r['status'], flush=True)
except Exception as ex:
    import traceback
    r.update(status='FAILED', error=repr(ex), traceback=traceback.format_exc()); save(); raise
