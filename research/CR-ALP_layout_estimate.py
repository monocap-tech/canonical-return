"""Rates from the layout comparison (TIM004 log extract) and the estimate with nothing stored.

usage: python3 CR-ALP_layout_estimate.py LOG_EXTRACT
"""
import re, sys
c = {}
for line in open(sys.argv[1]):
    m = re.match(r'(\w+) exit 0 full ([\d.]+) data ([\d.]+) peakMB (\d+) dataPeakMB (\d+) oleanKB (\d+)', line)
    if m:
        c[m[1]] = dict(kernel=float(m[2]) - float(m[3]), load=float(m[3]), peak=int(m[4]), kb=int(m[6]))
pairs = 16 * 425
mac4 = 4 * 425 * 43 * 2                      # pack16_contract43: 4 rows, 43 columns, two entries per pair
mac = c['pack16_contract43']['kernel'] / mac4
ent = (c['inplace_contract4']['kernel'] - pairs * 4 * 2 * mac) / pairs
pred43 = 4 * 425 * ent + mac4 * mac
print('multiply-add %.0f us, entry pair computed in place %.1f ms' % (mac * 1e6, ent * 1e3))
print('in place, 43 columns: predicted %.1f s, measured %.1f s (recomputing per column would be %.0f s)'
      % (pred43, c['inplace_contract43']['kernel'], 4 * 425 * ent * 43 + mac4 * mac))
for k in ('plain_check', 'pack4_check', 'pack16_check', 'pack64_check'):
    print('%-13s check %.1f s, load %.1f s, compiled %.1f KB per pair' % (k, c[k]['kernel'], c[k]['load'], c[k]['kb'] / pairs))
row_pairs, grams, macs, const_h = 836238, 218112, 51.1e6, 3.03     # as in the earlier estimates
hours = {'row entries, computed once': row_pairs * ent / 3600, 'gram entries (half a pair, inferred)': grams * ent / 2 / 3600,
         'contractions': macs * mac / 3600, 'per-frequency constants (TIM001)': const_h}
for k, v in hours.items():
    print('%-40s %.2f h' % (k, v))
print('total %.1f h' % sum(hours.values()))
