"""Writes loader.py: a copy of audits/w02_r57b_arb_rows.py that stops after its pinned input assembly and dumps
Y, the row indices, the lift support, the exact coefficient matrix and its scale to OUTDIR/inputs.pkl.
Only the hash-pinned input loading is reused; no evaluation code. Usage: python make_loader.py > /dev/null"""
src = open('custody/w02-int/audits/w02_r57b_arb_rows.py').read()
marker = "    save(); print('inputs PASS', p, Y.shape, 'support', len(ids), flush=True)\n"
assert src.count(marker) == 1
dump = marker + """    import pickle
    pickle.dump({'Y':Y,'ms':ms,'ids':[int(v) for v in ids],'C':Cmat,'CS':CS,'ec':ec,'bounds':bounds}, open(out/'inputs.pkl','wb'))
    sys.exit(0)
"""
open('/tmp/aud/scripts/loader.py', 'w').write(src.replace(marker, dump))
