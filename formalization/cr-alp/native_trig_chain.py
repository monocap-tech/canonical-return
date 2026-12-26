#!/usr/bin/env python3
"""Rerun an accepted bulk trigonometric batch (B001 or B002) with its own CI script.

  native_trig_chain.py BATCH prepare PROJECT EVIDENCE
  native_trig_chain.py BATCH compile PROJECT EVIDENCE K
  native_trig_chain.py BATCH collect SHARDS_DIR PREPARED OUT

bulk_trig_ci.py reads its batch from bulk/ACTIVE_BATCH.json, which names only the
last batch run (B002). This wrapper gives it the configuration recorded in the
batch's own custody directory instead (custody/cr-alp-bulk-trig/<run>/ACTIVE_BATCH.json)
and changes nothing else: inputs, pins, generation, red-team replay, compile and
audit are bulk_trig_ci.py's own.
"""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import bulk_trig_ci as T

CUSTODY={"B001":"custody/cr-alp-bulk-trig/B001-run-46196995982-attempt-1/",
         "B002":"custody/cr-alp-bulk-trig/B002-run-46199444787-attempt-1/"}

def config(name):
    cfg=json.loads(Path(CUSTODY[name]+"ACTIVE_BATCH.json").read_text())
    assert cfg["batch"]==name
    rec=json.loads(Path(CUSTODY[name]+"receipts.json").read_text())
    assert rec["status"]=="NATIVE_BULK_TRIG_BATCH_PASS" and rec["batch"]==cfg
    return cfg

if __name__=="__main__":
    name,step=sys.argv[1],sys.argv[2]
    cfg=config(name);T.batch=lambda:cfg
    {"prepare":T.prepare,"compile":T.compile_,"collect":T.collect}[step](*sys.argv[3:])
