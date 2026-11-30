"""Run the data section of CR-ALP_checks_eval.py and dump the certificate data, rounded.

usage: python3 -B CR-ALP_checks_dryrun_export.py SECTOR RECORD_TREE PACKAGE_DIR OUT.json [GRID_DIGITS]
"""
import json, sys
from decimal import Decimal as D
from pathlib import Path

RES = Path(__file__).resolve().parent
src = (RES / 'CR-ALP_checks_eval.py').read_text()


def cut(a, b):
    i = src.index(a)
    return src[i:src.index(b)]


head = src[:src.index('# ---------------------------------------------------------------- Gram matrices')]
data = cut('# ---------------------------------------------------------------- data',
           '# ---------------------------------------------------------------- coefficient vectors')
digits = int(sys.argv[5]) if len(sys.argv) > 5 else 80
argv = sys.argv[1:5]
g = {'__file__': str(RES / 'CR-ALP_checks_eval.py'), '__name__': 'eval_part'}
sys.argv = ['eval'] + argv
exec(compile(head + data, 'eval_part', 'exec'), g)
S = D(10) ** digits
r = lambda x: str(int((x * S).to_integral_value()))
json.dump({'sector': argv[0], 'grid_digits': digits, 'low': g['low'], 'bank': g['bank'],
           'Q': [[r(x) for x in row] for row in g['QL']], 'q': [r(x) for x in g['q_tr']],
           'd': [r(x) for x in g['d_tr']], 'lam': [r(x) for x in g['lam']], 'mu': r(g['mu']),
           'W': [[r(x) for x in row] for row in g['Wl']]}, open(argv[3], 'w'))
for k in ('QL', 'Wl'):
    m = [abs(x) for row in g[k] for x in row]
    print(k, 'max %.3e' % max(m), 'min %.3e' % min(m))
for k in ('q_tr', 'd_tr', 'lam'):
    m = [abs(x) for x in g[k]]
    print(k, 'max %.3e' % max(m))
