"""Extrapolate the TIM001 kernel timings to the operation counts of `CRALP.Checks`.

usage: python3 CR-ALP_kernel_cost_estimate.py TIM001_RESULTS_JSON
"""
import json, sys
r = json.load(open(sys.argv[1]))
rate = {k: r[k]['kernel_seconds'] / r[k]['units'] for k in r}
mac = rate['dot_8x2e12']          # seconds per exact multiply-add, theorems of 4096
ent = rate['entry_4096']          # seconds per divided difference with one division
step = rate['series_32x90']
psi = rate['psi_4freq']
lit = r['dot_2e15']['data_only']['seconds'] / (2 * r['dot_2e15']['units'])
lit_kb = (r['dot_2e15']['data_only']['peak_mb'] - r['dot_2e11']['data_only']['peak_mb']) * 1024 / (2 * (32768 - 2048))

FREQ = 2049
SERIES_STEPS = 800                # assumed: log, atan and 14 sin/cos per frequency
UNITS_PER_PAIR = 3                # assumed: one entry of B (2 units) and of C (1 unit)
G = 426
sectors = [(43, 981), (42, 982)]  # low modes, prefix rows
macs = pairs = grams = 0
for n, rows in sectors:
    dense = G - n + 2             # the low part of yq is a multiple of c: one aggregate per row
    macs += (rows * dense * n     # response rows
             + G * G * n + G * n * (n + 1) // 2    # my^T C my
             + rows * n * (n + 1) // 2             # Gp
             + rows * G + 2 * n * G)               # trial rows and small contractions
    pairs += rows * G
    grams += G * (G + 1) // 2 + n * G
literals = 2 * (2 * pairs + grams)          # interval entries, two endpoints each
hours = {
    'constants per frequency': FREQ * (psi + SERIES_STEPS * step) / 3600,
    'matrix entries': (UNITS_PER_PAIR * pairs + grams) * ent / 3600,
    'contractions': macs * mac / 3600,
    'elaborating entry literals': literals * lit / 3600,
}
print('rates: multiply-add %.0f us, entry unit %.1f ms, series step %.2f ms, digamma %.1f s, literal %.2f ms, %.0f KB per literal'
      % (mac * 1e6, ent * 1e3, step * 1e3, psi, lit * 1e3, lit_kb))
print('counts: multiply-adds %.1f M, row-generator pairs %.2f M, gram entries %.2f M, literals %.1f M'
      % (macs / 1e6, pairs / 1e6, grams / 1e6, literals / 1e6))
for k, v in hours.items():
    print('%-28s %.2f h' % (k, v))
print('total %.1f h' % sum(hours.values()))
