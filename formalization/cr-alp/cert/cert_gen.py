#!/usr/bin/env python3
"""Build the four integer positivity certificates of one sector from the dry-run matrices,
check them with a replica of `CRALP.Cert.certOk`, and emit a Lean test module.

usage: cert_gen.py SECTOR DATA.json OUTDIR        (SECTOR 1 = even, 2 = odd)
DATA.json comes from research/CR-ALP_checks_dryrun_export.py.  This is a TEST of the checker on
realistic matrices: the matrices are computed outside Lean here."""
import hashlib
import json
import runpy
import sys
import tempfile
from decimal import Decimal as Dm, localcontext
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALP = HERE.parent
REPO = ALP.parent.parent
NAMES = ['corrected', 'basis', 'prefix', 'residual']


def boxes(sector, data):
    """the four box matrices (grid 10^-80) whose positivity the sector needs"""
    old = sys.argv
    with tempfile.TemporaryDirectory() as tmp:
        sys.argv = ['dryrun', sector, data, str(ALP), str(Path(tmp) / 'out.json')]
        try:
            g = runpy.run_path(str(REPO / 'research' / 'CR-ALP_checks_dryrun.py'),
                               run_name='__main__')
        finally:
            sys.argv = old
    n, S, H, Gp = g['n'], g['R'].S, g['H'], g['Gp']
    sub, mul, pt, E = g['sub'], g['mul'], g['pt'], g['Emat']
    return n, S, {
        'corrected': [[sub(E[i][k], pt(H[i][k])) for k in range(n)] for i in range(n)],
        'basis': g['basis_box'],
        'prefix': [[sub(mul(pt(g['pi_']), pt(H[i][k])), Gp[i][k]) for k in range(n)]
                   for i in range(n)],
        'residual': g['rr_box'],
    }


def middle_radius(M):
    n = len(M)
    P = [[M[i][k][0] + M[i][k][1] + M[k][i][0] + M[k][i][1] for k in range(n)] for i in range(n)]
    T = [[M[i][k][1] - M[i][k][0] + M[k][i][1] - M[k][i][0] for k in range(n)] for i in range(n)]
    return P, T


def factor(K, P, T, zero):
    """integer L with L L^T close to K (P - diag D)"""
    n = len(P)
    if zero:
        return [[0] * n for _ in range(n)]
    D = [4 * sum(T[i]) + 10 ** 6 for i in range(n)]
    with localcontext() as c:
        c.prec = 200
        L = [[Dm(0)] * n for _ in range(n)]
        for i in range(n):
            for k in range(i + 1):
                s = Dm(K * (P[i][k] - (D[i] if i == k else 0))) - sum(
                    (L[i][m] * L[k][m] for m in range(k)), Dm(0))
                if i == k:
                    if s <= 0:
                        raise ValueError(f'pivot {i} not positive')
                    L[i][i] = s.sqrt()
                else:
                    L[i][k] = s / L[k][k]
        return [[int(x.to_integral_value()) for x in row] for row in L]


def cert_ok(K, n, P, T, L):
    """replica of CRALP.Cert.certOk"""
    if not K > 0:
        return False
    for X in (P, T, L):
        if len(X) != n or any(len(r) != n for r in X):
            return False
    for X in (P, T):
        if any(X[i][k] != X[k][i] for i in range(n) for k in range(n)):
            return False
    for i in range(n):
        d = K * P[i][i] - sum(a * b for a, b in zip(L[i], L[i]))
        tot = sum(abs(K * P[i][k] - sum(a * b for a, b in zip(L[i], L[k]))) + K * T[i][k]
                  for k in range(n))
        if not (d >= 0 and tot <= 2 * d):
            return False
    return True


def lit(x):
    return str(x) if x >= 0 else f'({x})'


def matrix(name, X):
    rows = [f'def {name}_{i} : List Int := [{", ".join(map(lit, r))}]' for i, r in enumerate(X)]
    rows.append(f'def {name} : List (List Int) := [{", ".join(f"{name}_{i}" for i in range(len(X)))}]')
    return '\n'.join(rows)


def main():
    sector, data, out = sys.argv[1], sys.argv[2], Path(sys.argv[3])
    out.mkdir(parents=True, exist_ok=True)
    n, S, Ms = boxes(sector, data)
    mod = f'CertTest{sector}'
    text = ['import CertCore',
            '',
            f'/-! Kernel test of the certificate checker, sector {sector}, size {n}. The matrices were',
            'computed outside Lean; this is a test of the checker and of its cost, not a proof step. -/',
            '',
            f'namespace CRALP.{mod}',
            'open CRALP.Pilot CRALP.Cert',
            'set_option maxRecDepth 100000', '']
    report = {'sector': int(sector), 'n': n, 'certificates': {}}
    prints = []
    for name in NAMES:
        P, T = middle_radius(Ms[name])
        L = factor(S, P, T, name == 'corrected')
        assert cert_ok(S, n, P, T, L), f'{name}: certificate fails in the replica'
        # negative control: the same data with one diagonal sign flipped must be rejected
        bad = [r[:] for r in P]
        bad[n - 1][n - 1] = -bad[n - 1][n - 1] - 1
        assert not cert_ok(S, n, bad, T, L), f'{name}: control not rejected'
        # smallest relative row margin, for the record
        m = []
        for i in range(n):
            d = S * P[i][i] - sum(a * a for a in L[i])
            tot = sum(abs(S * P[i][k] - sum(a * b for a, b in zip(L[i], L[k]))) + S * T[i][k]
                      for k in range(n))
            m.append((2 * d - tot) / d if d else 0.0)
        digits = max(len(str(abs(x))) for X in (P, T, L) for r in X for x in r)
        report['certificates'][name] = {'smallest_relative_row_margin': min(m),
                                        'max_digits': digits}
        for tag, X in (('P', P), ('T', T), ('L', L)):
            text.append(matrix(f'{name}{tag}', X))
        args = f'{name}P {name}T {name}L'
        text.append(f'theorem {name}_ok : certOk gS {n} {args} = true := by decide +kernel')
        text.append(f'theorem {name}_control : certOk gS {n} ({name}P.set {n - 1} '
                    f'(({name}P.getD {n - 1} []).set {n - 1} ({lit(bad[n - 1][n - 1])}))) '
                    f'{name}T {name}L = false := by decide +kernel')
        text.append('')
        prints += [f'#print axioms CRALP.{mod}.{name}_ok',
                   f'#print axioms CRALP.{mod}.{name}_control']
    text += [f'end CRALP.{mod}', ''] + prints + ['']
    body = '\n'.join(text)
    (out / f'{mod}.lean').write_text(body)
    report['bytes'] = len(body)
    report['sha256'] = hashlib.sha256(body.encode()).hexdigest()
    report['axiom_prints'] = len(prints)
    (out / f'{mod}.json').write_text(json.dumps(report, indent=1) + '\n')
    print(json.dumps(report, indent=1))


if __name__ == '__main__':
    main()
