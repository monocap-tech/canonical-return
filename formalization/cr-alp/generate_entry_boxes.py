#!/usr/bin/env python3
"""Write EntryBoxes.lean and EntryPairs.lean: boxes for 046's energy-matrix entries
(NativeFormAttachment.hss046, hb046, hbb046) for the 85 low modes, each mode in its own
parity frame (odd j: e = true; even j: e = false).

EntryBoxes: AI e j, the diagonal hss046 e j j, the mode-pole hb046 e j, the pole-pole hbb046 e.
EntryPairs: the off-diagonal hss046 e i j for i < j of the same parity.

Usage: generate_entry_boxes.py OUT_DIR
"""
import sys
from pathlib import Path
out=Path(sys.argv[1]);JS=range(1,86)
V="CRALP.GammaSine.v";NF="CRALP.NativeFormAttachment";PG="CRALP.PoleGamma";GE="CRALP.GammaEntries";AS="CRALP.Assemble"
NS=(2,3,4,5,7,8,9)
def par(j):return "true" if j%2 else "false"
def P(j):return "T" if j%2 else "F"
head=f"""import NativeFormAttachment
import PoleSeries

/-!
# Boxes for 046's energy-matrix entries at the 85 low modes

Each mode j sits in its own parity frame: odd j with e = true, even j with e = false.

* `ai<j>`: a box for `GammaEntries.AI e j`;
* `hssD<j>`: a box for the diagonal entry `NativeFormAttachment.hss046 e j j`;
* `hb<j>`: a box for the mode-pole entry `hb046 e j`;
* `hbbT`, `hbbF`: boxes for the pole-pole entry `hbb046 e`.

The rank-one pole term that `hss046`, `hb046`, `hbb046` remove from the literal entries is
removed symbolically, so it costs no width. Off-diagonal entries are in `EntryPairs`.
-/

namespace CRALP.EntryBoxes

open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.ResolventEnclosure
  CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes CRALP.PoleConst
  CRALP.PoleSeries

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def twoAinv : Grid := gdiv (point 2) aBox

theorem twoAinv_encl : Encl twoAinv (2 / CRALP.Assembly.a) := by
  have h := gdivSound (pointSound 2) aBox_encl aBox_pos
  rw [show ((2 : ℤ) : ℝ) = 2 by norm_num] at h
  exact h

def gb0B : Grid := minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox

/-! ## AI e j -/

def aiBox (e : Bool) (j : ℕ) (rsB thB : Grid) : Grid :=
  plus (gmul (vBox j) (minus rsB (gmul (negative (sgBox e)) (esBox (vBox j))))) thB

theorem ai_box (e : Bool) {{j : ℕ}} {{rsB thB : Grid}} (hrs : Encl rsB ({GE}.Rs ({V} j)))
    (hth : Encl thB ({GE}.th j)) : Encl (aiBox e j rsB thB) ({GE}.AI e j) := by
  have h := plusSound (gmulSound (vBox_encl j) (minusSound hrs
    (gmulSound (negativeSound (sg_encl e)) (es_at j)))) hth
  convert h using 1
  · rfl
  · (unfold {GE}.AI; try push_cast) <;> ring

/-! ## The diagonal entry -/

def hssDBox (e : Bool) (j : ℕ) (pdB gbB r2B : Grid) : Grid :=
  plus (negative pdB) (minus gbB (gmul (gmul twoAinv (gmul (vBox j) (vBox j)))
    (minus r2B (gmul (negative (sgBox e)) (e2sBox (vBox j))))))

theorem hssD_box (e : Bool) {{j : ℕ}} {{pdB gbB r2B : Grid}} (hpd : Encl pdB ({AS}.pD j))
    (hgb : Encl gbB (CRALP.Assembly.gammaBracket ({V} j))) (hr2 : Encl r2B ({GE}.R2s ({V} j))) :
    Encl (hssDBox e j pdB gbB r2B) ({NF}.hss046 e j j) := by
  have hD : {NF}.hss046 e j j = {AS}.bD e j
      - 2 * CRALP.Entries.sg e * {GE}.cm e j * {GE}.cm e j := by
    simp [{NF}.hss046, {AS}.bE]
  have h := plusSound (negativeSound hpd) (minusSound hgb (gmulSound (gmulSound twoAinv_encl
    (gmulSound (vBox_encl j) (vBox_encl j))) (minusSound hr2
      (gmulSound (negativeSound (sg_encl e)) (e2s_at j)))))
  rw [hD]
  convert h using 1
  · rfl
  · (unfold {AS}.bD {AS}.pD; try push_cast) <;> ring

/-! ## The mode-pole entry -/

def hbBox (e : Bool) (j : ℕ) (cmB pmpB lamB esPB : Grid) : Grid :=
  plus (negative pmpB) (minus (plus (gmul gb0B cmB)
      (gmul lamB (minus cmB (gdiv (pNeg e) (gmul sqA (vBox j))))))
    (gmul (gdiv (gmul (point 2) (vBox j)) sqA) esPB))

theorem hb_box (e : Bool) {{j : ℕ}} {{cmB pmpB lamB esPB : Grid}} (hcm : Encl cmB ({GE}.cm e j))
    (hpmp : Encl pmpB ({AS}.pMP e j)) (hlam : Encl lamB ({PG}.Lam j))
    (hes : Encl esPB ({PG}.EsP e j)) (hsv : 0 < (gmul sqA (vBox j)).lo) :
    Encl (hbBox e j cmB pmpB lamB esPB) ({NF}.hb046 e j) := by
  have hD : {NF}.hb046 e j = {AS}.bMP e j
      - 2 * CRALP.Entries.sg e * {GE}.cm e j * {PG}.Bm e := by
    simp [{NF}.hb046, {AS}.bE]
  have hsvE := gmulSound sqA_encl (vBox_encl j)
  have h := plusSound (negativeSound hpmp) (minusSound (plusSound (gmulSound gb0 hcm)
      (gmulSound hlam (minusSound hcm (gdivSound (b0_encl e) hsvE ⟨hsv, hi_pos hsvE hsv⟩))))
    (gmulSound (gdivSound (gmulSound (pointSound 2) (vBox_encl j)) sqA_encl sqA_pos) hes))
  rw [hD]
  convert h using 1
  · rfl
  · (unfold {AS}.bMP {AS}.pMP; try push_cast) <;> ring

/-! ## The pole-pole entry -/

def hbbBox (e : Bool) : Grid :=
  plus (negative (pppBox e)) (plus (plus (gmul gb0B (bmBox e))
    (minus (gmul (point 4) (bmBox e)) (khBox e))) (jtB e))

theorem hbb_box (e : Bool) : Encl (hbbBox e) ({NF}.hbb046 e) := by
  have hD : {NF}.hbb046 e = {AS}.bPP e
      - 2 * CRALP.Entries.sg e * {PG}.Bm e * {PG}.Bm e := by
    simp [{NF}.hbb046, {AS}.bE]
  have h := plusSound (negativeSound (ppp_box e)) (plusSound (plusSound (gmulSound gb0 (bm_encl e))
    (minusSound (gmulSound (pointSound 4) (bm_encl e)) (kh_encl e))) (jt_encl e))
  rw [hD]
  convert h using 1
  · rfl
  · (unfold {AS}.bPP {AS}.pPP; try push_cast) <;> ring

theorem hbbT : Encl (hbbBox true) ({NF}.hbb046 true) := hbb_box true
theorem hbbF : Encl (hbbBox false) ({NF}.hbb046 false) := hbb_box false

/-! ## Per mode -/

"""
names=["twoAinv_encl","ai_box","hssD_box","hb_box","hbb_box","hbbT","hbbF"]
body=""
for j in JS:
    t=f"{j:03d}";e=par(j);E=P(j)
    S_=" ".join(f"CRALP.BulkTrig.J{t}N{n}.Sin.out" for n in NS)
    C_=" ".join(f"CRALP.BulkTrig.J{t}N{n}.Cos.out" for n in NS)
    body+=f"""noncomputable def rsB{t} : Grid := gdiv d{t}.im (twoV {j})
def thB{t} : Grid := thBox {S_}
noncomputable def aiB{t} : Grid := aiBox {e} {j} rsB{t} thB{t}
theorem ai{t} : Encl aiB{t} ({GE}.AI {e} {j}) := ai_box {e} rs{t} th{t}
theorem hssD{t} : Encl (hssDBox {e} {j} (pdBox {j} {S_} {C_}) (minus d{t}.re logPiBox) (r2sBox {j} d{t}))
    ({NF}.hss046 {e} {j} {j}) := hssD_box {e} pd{t} gb{t} r2s{t}
theorem hb{t} : Encl (hbBox {e} {j} (cmBox {e} {j}) (pmpBox {e} {j} {C_} {S_}) lamBox{t}
    (esB {e} {j} (gdiv d{t}.im (twoV {j})) lamBox{t})) ({NF}.hb046 {e} {j}) :=
  hb_box {e} cm{E}{t} pmp{E}{t} lam{t} es{E}{t} (by decide +kernel)
"""
    names+=[f"ai{t}",f"hssD{t}",f"hb{t}"]
text=head+body.replace("theorem ai","theorem ai").replace("ai_box ","ai_box ")+"\nend CRALP.EntryBoxes\n\n"+"".join(f"#print axioms CRALP.EntryBoxes.{n}\n" for n in names)
(out/"EntryBoxes.lean").write_text(text)
nb=len(names)

pairs=[(i,j) for i in JS for j in JS if i<j and i%2==j%2]
ph=f"""import EntryBoxes

/-!
# Off-diagonal entry boxes

For each pair i < j of low modes with the same parity, a box for
`NativeFormAttachment.hss046 e i j` in that parity's frame ({len(pairs)} pairs). The
denominator `v j ^ 2 - v i ^ 2` is positive for i < j; its box's lower end is checked by
evaluation for each pair.
-/

namespace CRALP.EntryPairs

open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.ResolventEnclosure
  CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.EntryBoxes

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def dvv (i j : ℕ) : Grid := minus (gmul (vBox j) (vBox j)) (gmul (vBox i) (vBox i))

def hssNBox (i j : ℕ) (aiI aiJ : Grid) : Grid :=
  gdiv (gmul (negative twoAinv) (minus (gmul (vBox j) aiI) (gmul (vBox i) aiJ))) (dvv i j)

theorem hssN_box (e : Bool) {{i j : ℕ}} (hij : i ≠ j) {{aiI aiJ : Grid}}
    (hI : Encl aiI ({GE}.AI e i)) (hJ : Encl aiJ ({GE}.AI e j)) (hp : 0 < (dvv i j).lo) :
    Encl (hssNBox i j aiI aiJ) ({NF}.hss046 e i j) := by
  have hD : {NF}.hss046 e i j = {AS}.bN e i j
      - 2 * CRALP.Entries.sg e * {GE}.cm e i * {GE}.cm e j := by
    simp [{NF}.hss046, {AS}.bE, hij]
  have hd := minusSound (gmulSound (vBox_encl j) (vBox_encl j)) (gmulSound (vBox_encl i) (vBox_encl i))
  have h := gdivSound (gmulSound (negativeSound twoAinv_encl) (minusSound (gmulSound (vBox_encl j) hI)
    (gmulSound (vBox_encl i) hJ))) hd ⟨hp, hi_pos hd hp⟩
  rw [hD]
  convert h using 1
  · rfl
  · (unfold {AS}.bN; try push_cast) <;> ring

"""
pn=["hssN_box"]
for i,j in pairs:
    ti,tj=f"{i:03d}",f"{j:03d}";e=par(j)
    ph+=f"""theorem hssN{ti}_{tj} : Encl (hssNBox {i} {j} aiB{ti} aiB{tj}) ({NF}.hss046 {e} {i} {j}) :=
  hssN_box {e} (by norm_num) ai{ti} ai{tj} (by decide +kernel)
"""
    pn.append(f"hssN{ti}_{tj}")
ph+="\nend CRALP.EntryPairs\n\n"+"".join(f"#print axioms CRALP.EntryPairs.{n}\n" for n in pn)
ph=ph.replace("{GE}",GE).replace("{NF}",NF).replace("{AS}",AS)
(out/"EntryPairs.lean").write_text(ph)
print(nb,"EntryBoxes declarations;",len(pn),"EntryPairs declarations")
