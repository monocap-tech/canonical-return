"""Bulk-run estimate from the representative block (run 46479393641, AMD EPYC 9V45).

usage: python3 CR-ALP_block_estimate.py BL001_RECEIPTS

Frequencies and rows are measured. The last two lines are carried over from the earlier
operation-count model (CR-ALP_kernel_cost_estimate.py, rates from other machines), not measured
here. An extrapolation, not an end-to-end run.
"""
import json, sys

m = json.load(open(sys.argv[1]))['modules']
FREQS, ROWS = 2049, 981 + 982
freq_s = sum(m['BlockFreq%d' % k]['seconds'] for k in range(7)) / 429
row_s = sum(m['BlockRow%d' % r]['seconds'] for r in (851, 1023, 1535, 2047)) / 4

G = 426
other_macs = sum(G * G * n + G * n * (n + 1) // 2 + rows * n * (n + 1) // 2 + rows * G + 2 * n * G
                 for n, rows in ((43, 981), (42, 982)))
hours = {
    'frequencies, one pass (measured)': FREQS * freq_s / 3600,
    'tail rows as in the block (measured)': ROWS * row_s / 3600,
    'gram entries (inferred earlier)': 0.35,
    'other contractions (model, 151 us)': other_macs * 151e-6 / 3600,
}
print('per frequency %.2f s, per row %.1f s' % (freq_s, row_s))
for k, v in hours.items():
    print('%-40s %.2f h' % (k, v))
print('total %.1f h' % sum(hours.values()))
