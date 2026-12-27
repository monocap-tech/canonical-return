#!/usr/bin/env python3
"""Write the band box modules for CR-ALP-049's trial band, modes j = 86..205.

Each module imports the accepted low-mode module and adds only the per-mode theorems, with the
same statements and proofs as the low-mode generators (generate_prime_boxes.py,
generate_digamma_boxes.py, generate_pole_boxes.py, generate_pole_series.py,
generate_entry_boxes.py) emit for j = 1..85. Band mode j has the parity of its own sector:
odd j with e = true, even j with e = false.

* BandPrimeBoxes: th<j> (GammaEntries.th j), pd<j> (Assemble.pD j), from batch B003.
* BandDigammaBoxes: d<j>, gb<j>, rs<j>, from batch D002.
* BandPoleBoxes: denPos<j>, cm<E><j>, pmp<E><j>.
* BandPoleSeries: lam<j> (PoleGamma.Lam j), es<E><j> (PoleGamma.EsP e j).
* BandEntryBoxes: ai<j> (GammaEntries.AI e j), hb<j> (hb046 e j).

Usage: generate_band_boxes.py OUT_DIR
"""
import sys
from pathlib import Path
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True);JS=range(86,206);NS=(2,3,4,5,7,8,9)
V="CRALP.GammaSine.v";NF="CRALP.NativeFormAttachment";PG="CRALP.PoleGamma";GE="CRALP.GammaEntries"
def par(j):return "true" if j%2 else "false"
def P(j):return "T" if j%2 else "F"
SET="set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n"
def module(name,imports,ns,opens,doc,body,names):
    t="".join(f"import {m}\n" for m in imports)+f"\n/-!\n# {doc}\n-/\n\nnamespace {ns}\n\n{opens}\n\n{SET}\n{body}\nend {ns}\n\n"
    t+="".join(f"#print axioms {ns}.{n}\n" for n in names)
    (out/(name+".lean")).write_text(t);return len(names)
def trig(t,f):return " ".join(f"CRALP.BulkTrig.J{t}N{n}.{f}.out" for n in NS)
counts={}
# Prime boxes
body="";names=[]
for j in JS:
    t=f"{j:03d}";S_=trig(t,"Sin");C_=trig(t,"Cos")
    hs=" ".join(f"(sinAt (j := {j}) (z := {j}) (by norm_num) CRALP.BulkTrig.J{t}N{n}.sinActual)" for n in NS)
    hc=" ".join(f"(cosAt (j := {j}) (z := {j}) (by norm_num) CRALP.BulkTrig.J{t}N{n}.cosActual)" for n in NS)
    body+=f"""theorem th{t} : Encl (thBox {S_}) (CRALP.GammaEntries.th {j}) :=
  th_box {hs}
theorem pd{t} : Encl (pdBox {j} {S_} {C_}) (CRALP.Assemble.pD {j}) :=
  pd_box {hs} {hc} (by decide +kernel)
"""
    names+=[f"th{t}",f"pd{t}"]
counts["BandPrimeBoxes"]=module("BandPrimeBoxes",["PrimeBoxes"]+[f"TrigJ{j:03d}N{n}" for j in JS for n in NS],"CRALP.PrimeBoxes",
 "open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.ResolventEnclosure\n  CRALP.FrequencyBoxes",
 "Prime-term boxes at the 049 band modes 86..205 (batch B003 sine/cosine table)",body,names)
# Digamma boxes
body="";names=[]
for j in JS:
    t=f"{j:03d}";D=f"CRALP.DigammaFinal.J{t}"
    body+=f"""noncomputable def d{t} : DigAt {j} :=
  mk (vY {j} {j} (by norm_num)) {D}.outRe {D}.outIm {D}.outTr {D}.digammaActual
theorem gb{t} : Encl (minus d{t}.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v {j})) :=
  gb_box d{t}
theorem rs{t} : Encl (gdiv d{t}.im (twoV {j})) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v {j})) :=
  rs_box d{t} (by decide +kernel)
"""
    names+=[f"gb{t}",f"rs{t}"]
counts["BandDigammaBoxes"]=module("BandDigammaBoxes",["DigammaBoxes"]+[f"DigJ{j:03d}" for j in JS],"CRALP.DigammaBoxes",
 "open CRALP.GridTrace CRALP.ResolventEnclosure CRALP.FrequencyBoxes",
 "Digamma boxes at the 049 band modes 86..205 (batch D002)",body,names)
# Pole boxes (own parity only)
body="";names=[]
for j in JS:
    t=f"{j:03d}";e,E=par(j),P(j);C=trig(t,"Cos");Sx=trig(t,"Sin")
    hs=" ".join(f"(cosAt (j := {j}) (z := {j}) (by norm_num) CRALP.BulkTrig.J{t}N{n}.cosActual) (sinAt (j := {j}) (z := {j}) (by norm_num) CRALP.BulkTrig.J{t}N{n}.sinActual)" for n in NS)
    body+=f"""theorem denPos{t} : 0 < (denP {j}).lo := by decide +kernel
theorem cm{E}{t} : Encl (cmBox {e} {j}) (CRALP.GammaEntries.cm {e} {j}) := cm_box {e} {j} denPos{t}
theorem pmp{E}{t} : Encl (pmpBox {e} {j} {C} {Sx}) (CRALP.Assemble.pMP {e} {j}) :=
  pmp_box {e} {hs} denPos{t}
"""
    names+=[f"cm{E}{t}",f"pmp{E}{t}"]
counts["BandPoleBoxes"]=module("BandPoleBoxes",["PoleBoxes","BandPrimeBoxes"],"CRALP.PoleBoxes",
 "open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.RationalTrace\n  CRALP.ResolventEnclosure CRALP.FrequencyBoxes CRALP.PrimeBoxes",
 "Pole-term boxes at the 049 band modes 86..205, each in its own parity",body,names)
# Pole series: Lam (PoleConst namespace) and EsP (PoleSeries namespace), one module
body="";names=[]
lamb="";lnames=[]
for j in JS:
    t=f"{j:03d}"
    lamb+=f"""noncomputable def lamBox{t} : Grid := minus (minus d{t}.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam{t} : Encl lamBox{t} ({PG}.Lam {j}) := by
  unfold {PG}.Lam
  exact minusSound gb{t} gb0
"""
    lnames.append(f"lam{t}")
for j in JS:
    t=f"{j:03d}";e,E=par(j),P(j)
    body+=f"""theorem vqPos{t} : 0 < (vq {j}).lo := by decide +kernel
theorem v2Pos{t} : 0 < (gmul (point 2) (gmul (vBox {j}) (vBox {j}))).lo := by decide +kernel
theorem es{E}{t} : Encl (esB {e} {j} (gdiv d{t}.im (twoV {j})) lamBox{t}) ({PG}.EsP {e} {j}) :=
  es_box {e} rs{t} lam{t} vqPos{t} v2Pos{t}
"""
    names.append(f"es{E}{t}")
ps="".join(f"import {m}\n" for m in ("PoleSeries","BandDigammaBoxes","BandPoleBoxes"))
ps+=f"""
/-!
# Pole constants and pole series at the 049 band modes 86..205

`lam<j>` (in `PoleConst`) and `es<E><j>` (in `PoleSeries`), each mode in its own parity.
-/

namespace CRALP.PoleConst

open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.RationalTrace
  CRALP.ResolventEnclosure CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes

{SET}
{lamb}
end CRALP.PoleConst

namespace CRALP.PoleSeries

open Finset CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.RationalTrace
  CRALP.ResolventEnclosure CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes
  CRALP.PoleConst

{SET}
{body}
end CRALP.PoleSeries

"""+"".join(f"#print axioms CRALP.PoleConst.{n}\n" for n in lnames)+"".join(f"#print axioms CRALP.PoleSeries.{n}\n" for n in names)
(out/"BandPoleSeries.lean").write_text(ps);counts["BandPoleSeries"]=len(lnames)+len(names)
# Entry boxes
body="";names=[]
for j in JS:
    t=f"{j:03d}";e,E=par(j),P(j);S_=trig(t,"Sin");C_=trig(t,"Cos")
    body+=f"""noncomputable def rsB{t} : Grid := gdiv d{t}.im (twoV {j})
def thB{t} : Grid := thBox {S_}
noncomputable def aiB{t} : Grid := aiBox {e} {j} rsB{t} thB{t}
theorem ai{t} : Encl aiB{t} ({GE}.AI {e} {j}) := ai_box {e} rs{t} th{t}
theorem hb{t} : Encl (hbBox {e} {j} (cmBox {e} {j}) (pmpBox {e} {j} {C_} {S_}) lamBox{t}
    (esB {e} {j} (gdiv d{t}.im (twoV {j})) lamBox{t})) ({NF}.hb046 {e} {j}) :=
  hb_box {e} cm{E}{t} pmp{E}{t} lam{t} es{E}{t} (by decide +kernel)
"""
    names+=[f"ai{t}",f"hb{t}"]
counts["BandEntryBoxes"]=module("BandEntryBoxes",["EntryBoxes","BandPoleSeries"],"CRALP.EntryBoxes",
 "open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.ResolventEnclosure\n  CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes CRALP.PoleConst\n  CRALP.PoleSeries",
 "Entry boxes at the 049 band modes 86..205: AI e j and the mode-pole entry hb046 e j",body,names)
print(counts)
