#!/usr/bin/env python3
"""Compare layouts for the entry data on real pilot rows (core Lean only, timing only).

  plain    one numeral per endpoint, as in the pilot
  packK    K pairs packed into one numeral, decoded in the kernel
  inplace  nothing stored: the entries are computed inside the contraction
  string   a small text blob decoded in the kernel

Every layout runs the same check or contraction, so a wrong decoder fails to compile.

usage: pack_timing.py OUTDIR [--generate-only]
"""
import json, random, subprocess, sys, time, os
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import pilot_gen as P

out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
data = json.loads((HERE / 'pilot_input.json').read_text())
F = {int(j): P.parse(v) for j, v in data['freq'].items()}
gens = data['gens']
rows = data['rows'][::16]                    # 16 rows spread over the block range
assert len(rows) == 16
ZERO = ((0, 0), (0, 0))
table = [[ZERO if q == j else P.entry(F[q], F[j]) for q in gens] for j in rows]
rng = random.Random(2116)
Q = [[rng.randrange(-P.S, P.S) for _ in range(43)] for _ in gens]    # Q[generator][column]

W = max(abs(e[s][0]) for es in table for e in es for s in (0, 1)).bit_length() + 1
WIDTH = max(e[s][1] - e[s][0] for es in table for e in es for s in (0, 1))
assert WIDTH < 256
OFF = 1 << (W - 1)
FIELD = W + 8
PAIR = 2 * FIELD


def pack(es):
    x = 0
    for k, (r, c) in enumerate(es):
        v = (r[0] + OFF) | ((r[1] - r[0]) << W) | ((c[0] + OFF) << FIELD) | ((c[1] - c[0]) << (FIELD + W))
        x |= v << (k * PAIR)
    return x


i, box, freq_lit = P.i, P.box, P.freq_lit
HEAD = 'set_option maxRecDepth 200000\nset_option maxHeartbeats 0\nopen CRALP.Pilot\n'

COMMON = '''import PilotCore
''' + HEAD + ''.join('def f%d : Freq := %s\n' % (j, freq_lit(F[j])) for j in gens) \
    + 'def gens : List Freq := [%s]\n' % ','.join('f%d' % j for j in gens) \
    + ''.join('def g%d : Freq := %s\n' % (n, freq_lit(F[j])) for n, j in enumerate(rows)) \
    + '''def addScaled (r c : Int) : List Int → List Int → List Int
  | q :: qs, a :: as => (a + (r*q + c*q)) :: addScaled r c qs as
  | _, _ => []
def contract : List Ent → List (List Int) → List Int → List Int
  | e :: es, q :: qs, acc => contract es qs (addScaled e.r.lo e.c.lo q acc)
  | _, _, acc => acc
def compEnt (f g : Freq) : Ent :=
  if f.v.lo = g.v.lo then ⟨⟨0,0⟩,⟨0,0⟩⟩
  else if f.v.lo < g.v.lo then ⟨gneg (dd f.v g.v f.a g.a), gneg (dd f.v g.v f.t g.t)⟩
  else ⟨gneg (dd g.v f.v g.a f.a), gneg (dd g.v f.v g.t f.t)⟩
def contractComp (g : Freq) : List Freq → List (List Int) → List Int → List Int
  | f :: fs, q :: qs, acc => contractComp g fs qs (addScaled (compEnt f g).r.lo (compEnt f g).c.lo q acc)
  | _, _, acc => acc
def W : Nat := %d
def decodeOne (x : Nat) : Ent :=
  let rl : Int := Int.ofNat (x %% 2^W) - Int.ofNat (2^(W-1))
  let cl : Int := Int.ofNat ((x >>> (W+8)) %% 2^W) - Int.ofNat (2^(W-1))
  ⟨⟨rl, rl + Int.ofNat ((x >>> W) %% 256)⟩, ⟨cl, cl + Int.ofNat ((x >>> (W+8+W)) %% 256)⟩⟩
def decodeChunk : Nat → Nat → List Ent
  | 0, _ => []
  | n+1, x => decodeOne x :: decodeChunk n (x >>> (2*(W+8)))
def decodeRow (K : Nat) : Nat → List Nat → List Ent
  | _, [] => []
  | left, x :: xs => decodeChunk (min K left) x ++ decodeRow K (left - K) xs
''' % W + ''.join('def qg%d : List Int := [%s]\n' % (k, ','.join(map(i, q))) for k, q in enumerate(Q)) \
    + 'def qs43 : List (List Int) := [%s]\n' % ','.join('qg%d' % k for k in range(len(Q))) \
    + 'def qs4 : List (List Int) := qs43.map (fun q => q.take 4)\n'
(out / 'PackCommon.lean').write_text(COMMON)


def expected(n, k):
    return [sum((e[0][0] + e[1][0]) * Q[g][c] for g, e in enumerate(table[n])) for c in range(k)]


def lit(v):
    return '[%s]' % ','.join(map(i, v))


def zeros(k):
    return '[%s]' % ','.join(['0'] * k)


cases = {}


def case(name, defs, thms, **info):
    cases[name] = info
    (out / (name + '.lean')).write_text('import PackCommon\n' + HEAD + defs + thms)
    (out / (name + '_data.lean')).write_text('import PackCommon\n' + HEAD + defs)


N = len(gens)


def stored(name, rowdef, nrows, k, check=True, contraction=True):
    defs = ''.join(rowdef(n) for n in range(nrows))
    thms = ''
    for n in range(nrows):
        if check:
            thms += 'theorem ok%d : rowOk g%d gens row%d = true := by decide +kernel\n' % (n, n, n)
        if contraction:
            thms += 'theorem c%d : contract row%d qs%d %s = %s := by decide +kernel\n' % (
                n, n, k, zeros(k), lit(expected(n, k)))
    case(name, defs, thms, rows=nrows, columns=k, check=check, contraction=contraction)


def plain_row(n):
    return 'def row%d : List Ent := [%s]\n' % (n, ',\n'.join('⟨%s,%s⟩' % (box(r), box(c)) for r, c in table[n]))


def packed_row(K):
    def f(n):
        chunks = [pack(table[n][s:s + K]) for s in range(0, N, K)]
        return ('def blob%d : List Nat := [%s]\ndef row%d : List Ent := decodeRow %d %d blob%d\n'
                % (n, ',\n'.join(hex(x) for x in chunks), n, K, N, n))
    return f


stored('plain_check', plain_row, 16, 4, contraction=False)
stored('plain_contract4', plain_row, 16, 4, check=False)
for K in (4, 16, 64):
    stored('pack%d_check' % K, packed_row(K), 16, 4, contraction=False)
stored('pack16_contract4', packed_row(16), 16, 4, check=False)
stored('pack16_contract43', packed_row(16), 4, 43, check=False)
for name, nrows, k in (('inplace_contract4', 16, 4), ('inplace_contract43', 4, 43)):
    thms = ''.join('theorem c%d : contractComp g%d gens qs%d %s = %s := by decide +kernel\n'
                   % (n, n, k, zeros(k), lit(expected(n, k))) for n in range(nrows))
    case(name, '', thms, rows=nrows, columns=k, check=False, contraction=True)

# a text blob of 8 pairs, hex digits, decoded in the kernel
blob = pack(table[0][:8])
case('string_8pairs',
     'def hexVal (c : Char) : Nat := if c.toNat < 58 then c.toNat - 48 else c.toNat - 87\n'
     'def text : String := "%x"\n'
     'def parsed : Nat := text.toList.foldl (fun a c => a*16 + hexVal c) 0\n' % blob,
     'theorem s : parsed = %s := by decide +kernel\n' % hex(blob), pairs=8)

(out / 'cases.json').write_text(json.dumps({'W': W, 'max_width_units': WIDTH, 'pair_bits': PAIR, 'cases': cases}, indent=1))
print('bits per value', W, 'max width', WIDTH, 'bits per pair', PAIR)
if '--generate-only' in sys.argv:
    for p in sorted(out.glob('*.lean')):
        print(p.name, p.stat().st_size)
    sys.exit(0)

env = dict(os.environ, LEAN_PATH=str(out))


def compile_(src):
    mod = src.stem
    t = time.time()
    r = subprocess.run(['/usr/bin/time', '-f', 'MAXRSS %M', 'timeout', '600', 'lean', '-R', str(out),
                        '-o', str(out / (mod + '.olean')), str(src)], capture_output=True, text=True, env=env)
    secs = round(time.time() - t, 2)
    rss = [int(l.split()[1]) for l in r.stderr.splitlines() if l.startswith('MAXRSS')]
    olean = out / (mod + '.olean')
    return dict(seconds=secs, peak_mb=rss[-1] // 1024 if rss else None, exit=r.returncode,
                olean_kb=round(olean.stat().st_size / 1024) if olean.exists() else None,
                messages=(r.stdout + r.stderr)[:600])


for src in (HERE / 'PilotCore.lean',):
    (out / src.name).write_text(src.read_text())
base = {m: compile_(out / (m + '.lean')) for m in ('PilotCore', 'PackCommon')}
for m, v in base.items():
    print(m, v['exit'], v['seconds'], v['olean_kb'], v['messages'].replace('\n', ' | ')[:400], flush=True)
if any(v['exit'] for v in base.values()):
    sys.exit('shared module failed')
results = {'base': base}
for name, info in cases.items():
    full = compile_(out / (name + '.lean'))
    plain = compile_(out / (name + '_data.lean'))
    results[name] = dict(info, full=full, data_only=plain)
    print(name, 'exit', full['exit'], 'full', full['seconds'], 'data', plain['seconds'], 'peakMB', full['peak_mb'],
          'dataPeakMB', plain['peak_mb'], 'oleanKB', plain['olean_kb'],
          full['messages'].replace('\n', ' | ')[:300], flush=True)
    (out / 'results.json').write_text(json.dumps(results, indent=1))
for r in results.values():
    for v in (r.values() if 'full' in r or 'PilotCore' in r else []):
        if isinstance(v, dict):
            v.pop('messages', None)
print('RESULTS_JSON ' + json.dumps(results))
