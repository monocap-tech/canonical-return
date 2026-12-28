"""R5.7c (part 4): Arb (python-flint) check of the terminal receiver's symbol inputs (rigorous redo of R5.6w part A).
Inputs authenticated exactly as w02_r56w_receiver_inputs.py (receiver.npz, BK physical dictionary). With
d_j = Re psi(1/4 + i j pi/16) - log pi - (2/5) a_j - (3/5)(399/50), t = 1/2, as Arb balls:
  deficit weights: b_j >= 1 - 2 d_j (= (t - d_j)/t) for every dictionary label;
  surplus weights: d_j > t and alpha_j <= 1 - t/d_j for every surplus label (disjoint from the dictionary);
  completeness: every label of the parity below N = 56,000,000 with d_j < t is in the dictionary. This uses the
  R5.7c part 2 census (CENSUS result.json: every label >= 1024 outside the AQ/AS lists has d_j > t, and every AS label
  has d_j > t), so it remains to show that every AQ label and every label below 1024 either has d_j > t or is in the
  dictionary; beyond N, part 2's monotone bound applies.
Usage: python w02_r57c_arb_receiver_symbols.py OUTDIR even|odd CENSUS_RESULT_JSON [teeth]
"""
import hashlib, io, json, sys, subprocess, zipfile, tempfile
from pathlib import Path
import numpy as np
import flint
from flint import arb, acb, ctx
root = Path.cwd(); out = Path(sys.argv[1]).resolve(); out.mkdir(parents=True, exist_ok=True); par = sys.argv[2]; assert par in ('even', 'odd')
census = json.loads(Path(sys.argv[3]).read_text()); CONTROL = sys.argv[4] if len(sys.argv) > 4 else None; assert CONTROL in (None, 'teeth')
PREC = 96; ctx.prec = PREC; N = 56_000_000
sha = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
git = lambda c, p: subprocess.check_output(['git', 'show', c + ':' + p])
ls = lambda c, p: subprocess.check_output(['git', 'ls-tree', '-r', '--name-only', c, p]).decode().split()
npz = lambda b: np.load(io.BytesIO(b), allow_pickle=False)
res = {'status': 'INCOMPLETE', 'parity': par, 'control': CONTROL, 'scope': 'terminal receiver symbol inputs (deficit and surplus weights, dictionary completeness)',
       'grade': 'rigorous ball arithmetic (python-flint ' + flint.__version__ + ', ' + str(PREC) + ' bits)', 'promotion': 'WITHHELD', 'standing_conditional_index': 202}
def save(): (out / 'result.json').write_text(json.dumps(res, indent=2) + '\n')
save()
try:
    assert census['status'] == 'PASS_SYMBOL_CENSUS_MATCHES_SOURCE_ARRAYS' and census['control'] is None and census['beyond_N']['pass']
    even = par == 'even'; pm = 0 if even else 1
    tref = '8ee191f8028afa6b69b89878b2eaf1269e1f21f1' if even else '6de0f57e81c694695cb05ba84b3487c795ed04c3'
    tpath = 'custody/w02-int/' + ('r429-even-refined-terminal' if even else 'r33b-continuous') + '/'
    rdir = 'custody/w02-int/' + ('r423-even-receiver' if even else 'r33a-receiver') + '/'
    recsha = 'bda3b374da5258668f4403f12729810332812c24f6275c691c4e6c1a76427e3d' if even else 'c11d51ae60751ca7825a0c2f6623f4ea6d0b1a88499de27bdb59c2c18adb41fd'
    rec = json.loads(git(tref, tpath + 'result.json')); assert rec['status'] == 'PASS'
    rc = rec['receiver_evidence']; vb = git(rc, rdir + 'receiver.npz'); assert sha(vb) == recsha; v = npz(vb)
    if even:
        ir = json.loads(git('2e3c88ad281ee08f02e5ad43641c6f4e58553543', 'custody/w02-int/r40-even-inventory/result.json'))
        inv = {(x['stage'], x['member']): x for x in json.loads(git('2e3c88ad281ee08f02e5ad43641c6f4e58553543', 'custody/w02-int/r40-even-inventory/inventory.json'))}
        raw = b''.join(git(rc, n) for n in sorted(ls(rc, 'custody/T1D-archives/parts/CR-INT-T1D-BK-reproducibility.zip')))
        assert len(raw) == ir['archives']['BK']['bytes'] and sha(raw) == ir['archives']['BK']['sha256']; zk = zipfile.ZipFile(io.BytesIO(raw))
        b = zk.read('even/physical_dictionary.npz'); x = inv[('BK', 'even/physical_dictionary.npz')]; assert len(b) == x['bytes'] and sha(b) == x['sha256']; pd = npz(b)
    else:
        dref = '8170edbf61eb079a1602cc51dbb5b2ea1921d066'; dd = 'custody/w02-int/exceptional-dictionary/'
        drec = json.loads(git(dref, dd + 'result.json')); b1 = git(dref, dd + 'physical_dictionary.npz'); assert sha(b1) == drec['source']['dictionary_sha256']; pd = npz(b1)
    j = pd['indices'].astype(np.int64); WS = int(pd['weight_scale']); bw = pd['weights']
    assert int(pd['parity']) == pm and np.all(j % 2 == pm) and np.array_equal(j, v['trig_indices'])
    rj = v['surplus_indices'].astype(np.int64); al = v['surplus_weights']; assert np.all(rj % 2 == pm) and not np.intersect1d(rj, j).size
    LP = [(2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3),(11,11),(13,13),(16,2),(17,17),(19,19),(23,23),(25,5),(27,3),(29,29),(31,31),(32,2),(37,37),(41,41),(43,43),(47,47),(49,7),(53,53)]
    pi = arb.pi(); logpi = pi.log(); K = [(arb(q).log() / arb(n).sqrt(), pi * arb(n).log() / 8) for n, q in LP]; t = arb(1) / 2; lam = arb(399) / 50
    SIGN = 1 if CONTROL == 'teeth' else -1
    def d(jj):
        a = 2 * sum((kn * (jj * th).cos() for kn, th in K), arb(0))
        return acb(arb(1) / 4, pi * jj / 16).digamma().real - logpi + SIGN * 2 * a / 5 - 3 * lam / 5
    # deficit weights
    fb = 0; ml = None
    for jj, bb in zip(j.tolist(), bw.tolist()):
        g = arb(int(bb)) / WS - (1 - 2 * d(jj))
        if not bool(g >= 0): fb += 1
        ml = g.lower() if ml is None else ml.min(g.lower())
    res['deficit_weights'] = {'labels': len(j), 'failures': fb, 'min_margin_lower': float(ml)}; save()
    if CONTROL == 'teeth':
        assert fb > 100; res['status'] = 'CONTROL_FAILS_AS_REQUIRED'; save(); print(par, res['status'], fb); sys.exit(0)
    # surplus weights (stored on a 1e8 grid, as R5.6w reads them)
    fs = 0; ms = None; md = None
    for jj, aa in zip(rj.tolist(), al.tolist()):
        dv = d(jj); a_ = arb(int(aa)) / 10**8; g = 1 - t / dv - a_
        if not (bool(dv > t) and bool(g >= 0) and int(aa) > 0): fs += 1
        ms = g.lower() if ms is None else ms.min(g.lower()); md = (dv - t).lower() if md is None else md.min((dv - t).lower())
    res['surplus_weights'] = {'labels': len(rj), 'failures': fs, 'min_alpha_margin_lower': float(ms), 'min_d_minus_t_lower': float(md)}; save()
    # completeness
    lineage = json.loads((root / 'custody/w02-int/r54d4c1-metric-lineage/result.json').read_text()); pin = lineage['archives']['BD']['sha256']
    raw = b''.join(q.read_bytes() for q in sorted((root / 'custody/T1D-archives/parts/CR-INT-T1D-BD-reproducibility.zip').glob('part-*.bin'))); assert sha(raw) == pin
    zb = zipfile.ZipFile(io.BytesIO(raw)); aq = npz(zb.read('aq_deficits.npz')); jd = aq[f'j{pm}'].astype(np.int64)
    jset = set(j.tolist()); miss = []; undecided_in = 0
    for jj in list(range(pm, 1024, 2)) + jd.tolist():
        dv = d(jj)
        if bool(dv > t): continue
        if jj in jset: undecided_in += 1; continue
        miss.append(jj)
    c = census[par]; assert c['unlisted_failures'] == 0 and c['surplus_failures'] == 0
    res['completeness'] = {'labels_below_1024_and_AQ_checked': len(range(pm, 1024, 2)) + len(jd), 'not_certified_above_t_but_in_dictionary': undecided_in,
                           'missing_from_dictionary': len(miss), 'missing_examples': miss[:20],
                           'census_unlisted_min_d_lower': c['unlisted_min_d_lower'], 'census_beyond_N_lower': census['beyond_N']['d_lower_bound']}
    save()
    assert fb == 0 and fs == 0 and not miss
    res['status'] = 'PASS_ARB_RECEIVER_SYMBOL_INPUTS'; res['remaining'] = ['receiver coefficient assembly (R5.6w part B, float) not redone', 'independent audit pending']; save()
    print(par, res['status'], res['deficit_weights'], res['surplus_weights'], res['completeness'], flush=True)
except SystemExit: raise
except Exception as ex:
    res.update(status='FAILED', error=repr(ex)); save(); raise
