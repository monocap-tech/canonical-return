#!/usr/bin/env python3
"""Compose the proved remainder bound with each accepted finite expression.

Usage: generate_digamma.py PSI_RESULTS PSI_REAL_RESULTS OUT
The endpoints written are those returned by the original 046 psi_pair; Lean checks that each equals
the accepted box widened by 10^50 raw units.
"""
import hashlib,json,sys
from pathlib import Path
psi,real,out=map(Path,sys.argv[1:4]);out.mkdir(parents=True,exist_ok=True)
P=json.loads(psi.read_text());R=json.loads(real.read_text())
assert P["scale"]==R["scale"]==str(10**340) and P["remainder_widening_raw"]==R["remainder_widening_raw"]==str(10**50)
assert sorted(v["j"] for v in P["frequencies"].values())==list(range(1,86))
assert sorted(v["a"] for v in R["arguments"].values())==[1,4,5,6]
box=lambda e:f"⟨{int(e[0])}, {int(e[1])}⟩"
hashes={}
def emit(name,text):
    data=text.encode();(out/name).write_bytes(data);hashes[name]=hashlib.sha256(data).hexdigest()
for tag,v in sorted(P["frequencies"].items()):
    j=v["j"];assert tag==f"J{j:03d}"
    Y=f"(((({j}:ℤ):ℝ)*(Real.pi/(11/5)))/2)"
    z=f"((1/4 : ℂ) + (({Y} : ℝ) : ℂ) * Complex.I)"
    old=f"CRALP.BulkPsi.{tag}"
    defs="".join(f"def {n} : Grid := {box(e)}\n" for n,e in zip(("outRe","outIm","outTr"),v["original"]))
    emit(f"Dig{tag}.lean",f"""import DigammaLink
import Psi{tag}
namespace CRALP.DigammaFinal.{tag}
open CRALP.GridTrace CRALP.DigammaLink
set_option maxRecDepth 200000
set_option maxHeartbeats 0
{defs}theorem reW : outRe = widenR {old}.re := by decide +kernel
theorem imW : outIm = widenR {old}.im := by decide +kernel
theorem trW : outTr = widenR {old}.tr := by decide +kernel
theorem digammaActual :
    Encl outRe (Complex.digamma {z}).re ∧
    Encl outIm (Complex.digamma {z}).im ∧
    Encl outTr (deriv Complex.digamma {z}).re := by
  have h := {old}.psiActual
  have r := freqEncl {Y} h.1 h.2.1 h.2.2
  rw [zs_zero] at r
  rw [reW, imW, trW]
  exact r
end CRALP.DigammaFinal.{tag}
#print axioms CRALP.DigammaFinal.{tag}.digammaActual
""")
body="";names=[]
for tag,v in sorted(R["arguments"].items()):
    a=v["a"];assert tag==f"A{a}"
    body+=f"""def out{tag} : Grid := {box(v["original"])}
theorem w{tag} : out{tag} = widenR CRALP.PsiReal.{tag}.re := by decide +kernel
theorem digamma{tag} : Encl out{tag} (Complex.digamma ((({a}:ℤ):ℂ)/4)).re := by
  rw [w{tag}]
  exact realEncl {a} (by decide) CRALP.PsiReal.{tag}.psiRealActual
"""
    names.append(f"CRALP.DigammaFinal.RealArgs.digamma{tag}")
imports="".join(f"import PsiReal{t}\n" for t in sorted(R["arguments"]))
emit("DigReal.lean",f"""import DigammaLink
{imports}namespace CRALP.DigammaFinal.RealArgs
open CRALP.GridTrace CRALP.DigammaLink
set_option maxRecDepth 200000
set_option maxHeartbeats 0
{body}end CRALP.DigammaFinal.RealArgs
"""+"".join(f"#print axioms {n}\n" for n in names))
(out/"generated.sha256").write_text("".join(f"{hashes[k]}  {k}\n" for k in sorted(hashes)))
print("modules",len(hashes))
