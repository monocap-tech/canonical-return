"""Generate the pilot data modules from pilot_input.json (integer arithmetic only).

usage: python3 pilot_gen.py pilot_input.json OUTDIR
"""
import json, random, sys
from pathlib import Path

S = 10 ** 80
BLOCK = 64
COLUMNS = 4


def fl(n, d): assert d > 0; return n // d
def ce(n, d): assert d > 0; return -((-n) // d)
def gneg(a): return (-a[1], -a[0])
def gsub(a, b): return (a[0] - b[1], a[1] - b[0])


def gmul(a, b):
    z = [x * y for x in a for y in b]
    return (fl(min(z), S), ce(max(z), S))


def gdiv(a, b):
    assert b[0] > 0 and b[1] > 0
    return (min(fl(x * S, y) for x in a for y in b), max(ce(x * S, y) for x in a for y in b))


KBOX = (fl(20 * S, 11), ce(20 * S, 11))


def parse(six):
    n = [int(x) for x in six]
    return ((n[0], n[1]), (n[2], n[3]), (n[4], n[5]))


def entry(f, g):
    """(r, c) boxes of the pair, as `pairOk` recomputes them."""
    if not f[0][0] < g[0][0]:
        f, g = g, f
    assert f[0][0] < g[0][0]
    den = gsub(gmul(g[0], g[0]), gmul(f[0], f[0]))

    def dd(k):
        return gdiv(gmul(KBOX, gsub(gmul(g[0], f[k]), gmul(f[0], g[k]))), den)
    return gneg(dd(1)), gneg(dd(2))


def i(z): return str(z) if z >= 0 else '(%d)' % z
def box(b): return '⟨%s,%s⟩' % (i(b[0]), i(b[1]))
def freq_lit(f): return '⟨%s,%s,%s⟩' % tuple(box(b) for b in f)


HEAD = 'set_option maxRecDepth 200000\nset_option maxHeartbeats 0\nnamespace CRALP.Pilot.PilotData\n'
TAIL = 'end CRALP.Pilot.PilotData\n'


def main(inp, out):
    d = json.loads(Path(inp).read_text())
    out = Path(out)
    F = {int(j): parse(v) for j, v in d['freq'].items()}
    gens, rows = d['gens'], d['rows']
    (out / 'PilotFreq.lean').write_text(
        'import PilotCore\n' + HEAD + 'open CRALP.Pilot\n'
        + ''.join('def f%d : Freq := %s\n' % (j, freq_lit(F[j])) for j in gens)
        + 'def gens : List Freq := [%s]\n' % ','.join('f%d' % j for j in gens) + TAIL)
    table, counts, pairs = [], {}, 0
    blocks = [rows[k:k + BLOCK] for k in range(0, len(rows), BLOCK)]
    for k, block in enumerate(blocks):
        defs, thms, prints = [], [], []
        for t, j in enumerate(block):
            n = k * BLOCK + t
            es = []
            for q in gens:
                e = ((0, 0), (0, 0)) if q == j else entry(F[q], F[j])
                pairs += q != j
                es.append(e)
            table.append(es)
            defs.append('def row%dfreq : Freq := %s\ndef row%d : List Ent := [%s]\n'
                        % (n, freq_lit(F[j]), n, ',\n'.join('⟨%s,%s⟩' % (box(r), box(c)) for r, c in es)))
            thms.append('theorem ok%d : rowOk row%dfreq gens row%d = true := by decide +kernel\n' % (n, n, n))
            prints.append('#print axioms CRALP.Pilot.PilotData.ok%d\n' % n)
        head = 'import PilotFreq\n' + HEAD + 'open CRALP.Pilot\n'
        (out / ('PilotData%d.lean' % k)).write_text(head + ''.join(defs + thms) + TAIL + ''.join(prints))
        counts['PilotData%d' % k] = len(block)
        if k == 0:
            (out / 'PilotPlain.lean').write_text(head + ''.join(defs) + TAIL)
    imports = ''.join('import PilotData%d\n' % k for k in range(len(blocks)))
    (out / 'PilotImport.lean').write_text(imports + 'def pilotImportMarker : Nat := 0\n')
    rng = random.Random(1129)
    qs = [[rng.randrange(-S, S) for _ in gens] for _ in range(COLUMNS)]
    body = [imports, HEAD, 'open CRALP.Pilot\n']
    body += ['def q%d : List Int := [%s]\n' % (c, ','.join(map(i, q))) for c, q in enumerate(qs)]
    prints = []
    for n, es in enumerate(table):
        vals = [sum(e[s][0] * x for e, x in zip(es, q)) for q in qs for s in (0, 1)]
        lhs = ','.join('%s row%d q%d' % (f, n, c) for c in range(COLUMNS) for f in ('dotR', 'dotC'))
        body.append('theorem dot%d : [%s] = [%s] := by decide +kernel\n' % (n, lhs, ','.join(map(i, vals))))
        prints.append('#print axioms CRALP.Pilot.PilotData.dot%d\n' % n)
    (out / 'PilotUse.lean').write_text(''.join(body) + TAIL + ''.join(prints))
    counts['PilotUse'] = len(table)
    info = {'rows': len(table), 'generators': len(gens), 'pairs': pairs, 'modules': len(blocks),
            'multiply_adds': len(table) * len(gens) * COLUMNS * 2, 'audit_counts': counts}
    (out / 'pilot-info.json').write_text(json.dumps(info, indent=1) + '\n')
    print(info['rows'], 'rows', pairs, 'pairs', info['multiply_adds'], 'multiply-adds')


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
