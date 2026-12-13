"""R5.5 reproducible pin and exact terminal-scope audit; no theorem proof.
Run from a clone with access to the original repository. Fetches only missing commit
objects from origin; no source or data mutation, no numerical replay.
"""
import hashlib,json,subprocess,sys
from fractions import Fraction
from pathlib import Path
manifest=Path(sys.argv[1] if len(sys.argv)>1 else 'custody/w02-int/r55-assumption-ledger/manifest.json')
m=json.loads(manifest.read_text())
def git(*args):return subprocess.check_output(['git',*args])
def read(pin):
    c=pin['commit']
    if subprocess.run(['git','cat-file','-e',c+'^{commit}'],capture_output=True).returncode:
        subprocess.run(['git','fetch','--no-tags','origin',c],check=True)
    raw=git('show',c+':'+pin['path'])
    blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    assert blob==pin['blob'],pin
    return raw
receipts=m['original_receipts']+m['additional_receipts']
for pin in receipts:
    d=json.loads(read(pin))
    assert d['status']==pin['status'],pin
for pin in m['analytical_documents']:read(pin)
assert len(receipts)==32 and len(m['analytical_documents'])==7
p=m['parities']
assert all(x['exceptional']-x['rank']==x['residual'] and Fraction(x['terminal_lower'])>0 for x in p.values())
assert sum(x['residual'] for x in p.values())==m['standing_conditional_index']==202
assert m['unconditional_admission']==m['lean']==m['independent_verification']=='NOT_CLAIMED'
print(json.dumps({'status':'PASS_LEDGER_PINS_AND_SCOPE','receipts':len(receipts),'analytical_documents':len(m['analytical_documents']),'conditional_negative_index_upper':202},indent=2))
