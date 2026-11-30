"""Write pilot_input.json: boxes of v_j, AI_j, th_j (even sector) from the local evaluation.

Run once, locally, from research/: python3 ../formalization/cr-alp/pilot/make_input.py TREE PKG OUT
The boxes come from 130-digit point values. They are NOT proven enclosures.
"""
import json, sys
from pathlib import Path
script = Path('CR-ALP_checks_eval.py').resolve()
head = script.read_text().split('# ---------------------------------------------------------------- Gram matrices')[0]
tree, pkg, out = sys.argv[1], sys.argv[2], sys.argv[3]
sys.argv = ['x', '1', tree, pkg, '/dev/null']
g = {'__name__': 'x', '__file__': str(script)}
exec(compile(head, 'head', 'exec'), g)
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pilot_gen as P
D = g['D']
low = g['low']
rows_all = [j for j in g['parity_low'] if j not in set(low)]
gens = low + [j for j in rows_all if j <= 849]
assert len(gens) == 425
rows = [rows_all[(i * len(rows_all)) // 256] for i in range(256)]
need = sorted(set(gens) | set(rows))


def box(x):
    n = int((x * D(P.S)).to_integral_value(rounding='ROUND_FLOOR'))
    return [n - 1, n + 2]


val = {j: (g['V'][j], g['AI'][j], sum(g['WT'][n] * g['TR'][n, j][1] for n in g['NS'])) for j in need}
freq = {str(j): [str(e) for x in val[j] for e in box(x)] for j in need}

# every computed entry box must contain the point value from the evaluation's own formulas
F = {j: P.parse(freq[str(j)]) for j in need}
worst = D(0)
for r in rows:
    for i in gens:
        if i == r:
            continue
        en = P.entry(F[i], F[r])
        lo, hi = sorted((i, r))
        truth_r = g['bN'](lo, hi) - 2 * g['sg'] * g['cm'][lo] * g['cm'][hi]
        truth_c = -g['pN'](lo, hi)
        for (a, b), t in ((en[0], truth_r), (en[1], truth_c)):
            assert D(a) / P.S <= t <= D(b) / P.S, (i, r)
            worst = max(worst, D(b - a) / P.S)
print('pairs checked against point values; widest box %.2e' % float(worst))
Path(out).write_text(json.dumps({'sector': 'even', 'gens': gens, 'rows': rows, 'freq': freq}, separators=(',', ':')) + '\n')
