"""Reproduce R4.42 receipt reconciliation from frozen Git objects.
Run from a clone with all R4.42 evidence branches fetched. No regeneration.
The additional binary SHA-256 checks are mandatory here.
"""
import hashlib,json,re,subprocess,sys
from fractions import Fraction
from pathlib import Path
sys.set_int_max_str_digits(0)
report=Path(sys.argv[1]) if len(sys.argv)>1 else Path("custody/w02-int/r442-historical-reconciliation/result.json")
v=json.loads(report.read_text())
def git(*args):
    return subprocess.check_output(["git",*args])
def read(commit,path):
    return git("show",commit+":"+path)
def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
base=v["source_head"]
wf=read(base,".github/workflows/cr-int-w02-r442-historical-correctors.yml").decode()
pins={label:(path,h) for label,path,h in re.findall(r"^\s+(\w+) (custody/\S+\.npz) ([0-9a-f]{40})$",wf,re.M)}
totals={"even":128,"odd":368}; seen={p:set() for p in totals}; labels=set()
assert v["status"]=="PASS_R442_HISTORICAL_RECEIPT_RECONCILIATION" and v["promotion"]=="WITHHELD"
assert len(v["records"])==len(pins)==22
for x in v["records"]:
    label=x["label"]; p=x["parity"]; c=x["commit"]; path=x["receipt_path"]
    assert label not in labels; labels.add(label)
    assert git("rev-parse",c+"^").decode().strip()==base
    raw=read(c,path); assert blob(raw)==x["receipt_blob"]
    a=json.loads(raw); e=a["extension"]
    assert a["status"]=="PASS_HISTORICAL_CORRECTOR_REPLAY" and a["promotion"]=="WITHHELD" and a["parity"]==p
    assert (a["input_path"],a["input_git_blob"])==pins[label]==(x["input_path"],x["input_git_blob"])
    assert e["columns"]==16 and e["literal_P_Pn"]==e["literal_merged_columns"]=="PASS"
    assert e["exact_constraint_rows"]==(125 if p=="even" else 123) and e["exact_moment_rows"]==4
    assert 0<=Fraction(e["replayed_radius"])<=Fraction(e["original_radius"])
    assert 0<=Fraction(e["right_inverse_residual"])<1
    start,stop=e["merged_column_start_zero_based"],e["merged_column_stop_exclusive"]
    assert (start,stop)==(x["start"],x["stop"]) and 0<=start<stop<=totals[p]-16 and stop-start==16
    slots=set(range(start,stop)); assert not seen[p]&slots; seen[p]|=slots
    binary=read(c,path.rsplit("/",1)[0]+"/corrector-enclosure.npz")
    assert blob(binary)==x["enclosure_git_blob"]
    assert hashlib.sha256(binary).hexdigest()==x["enclosure_sha256"]==a["output_sha256"]
assert labels==set(pins)
# Include the prior R4.41 physical final extensions only after receipt readback.
for p,c in [("even","c1dac4c3566bc4354d69b938572a486638ff2f9d"),("odd","c5291a798214e2f4814fca4715f7ab4932b4c6a8")]:
    a=json.loads(read(c,"custody/w02-int/r441-corrector-replay/"+p+"/result.json"))
    assert a["status"]=="PASS_CORRECTOR_EXTENSION_REPLAY" and a["parity"]==p and a["extension"]["columns"]==16
    assert a["earlier_merged_columns"]==totals[p]-16
    assert 0<=Fraction(a["extension"]["replayed_radius"])<=Fraction(a["extension"]["original_radius"])
    if p=="odd":
        assert a["kernel"]["columns"]==16 and 0<=Fraction(a["kernel"]["replayed_radius"])<=Fraction(a["kernel"]["original_radius"])
    seen[p]|=set(range(totals[p]-16,totals[p]))
gap={p:sorted(set(range(totals[p]))-seen[p]) for p in totals}
assert gap==v["missing_physical_columns_zero_based"]=={"even":list(range(48)),"odd":list(range(64))}
assert sum(map(len,seen.values()))+16==v["cumulative_covered_columns"]==400
print("PASS: 22 historical receipts and enclosure hashes; 400/512 cumulative, 112 initial columns outstanding")
