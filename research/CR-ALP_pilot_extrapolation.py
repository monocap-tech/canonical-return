"""Scale the pilot-block measurements to both parities.

usage: python3 CR-ALP_pilot_extrapolation.py PILOT_RECEIPTS TIM001_RESULTS
"""
import json, sys
r = json.load(open(sys.argv[1])); t = json.load(open(sys.argv[2]))
m, info = r['modules'], r['info']
data = ['PilotData%d' % k for k in range(info['modules'])]
per_pair = sum(m[d]['seconds'] for d in data) / info['pairs']
olean_kb = sum(m[d]['olean_mb'] for d in data) * 1000 / info['pairs']
mac = m['PilotUse']['seconds'] / info['multiply_adds']
row_pairs = 426 * (981 + 982)
grams = 2 * (426 * 427 // 2) + 426 * (43 + 42)   # as in the TIM001 estimate
macs = 51.1e6                                                                # as in the TIM001 estimate
const_h = 2049 * (t['psi_4freq']['kernel_seconds'] / 4
                  + 800 * t['series_32x90']['kernel_seconds'] / t['series_32x90']['units']) / 3600
hours = {'row entries (measured)': row_pairs * per_pair / 3600,
         'gram entries (half a pair each, inferred)': grams * per_pair / 2 / 3600,
         'contractions (measured rate)': macs * mac / 3600,
         'per-frequency constants (TIM001, not piloted)': const_h}
print('per pair %.1f ms, %.1f KB compiled; multiply-add %.0f us' % (per_pair * 1e3, olean_kb, mac * 1e6))
print('row pairs %d, gram entries %d' % (row_pairs, grams))
for k, v in hours.items():
    print('%-48s %.2f h' % (k, v))
print('total %.1f h' % sum(hours.values()))
print('compiled data about %.1f GB' % ((row_pairs + grams / 2) * olean_kb / 1e6))
