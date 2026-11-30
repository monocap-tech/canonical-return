#!/usr/bin/env python3
"""Write the block modules: a representative block of the even sector, end to end.

4 tail rows against the 425 low and bank frequencies, 43 columns, response and correction
entries. Every frequency used is checked by the one-pass computation; the entries are computed
in place inside the contraction. Column values are arbitrary seeded integers.

  block_gen.py OUT
"""
import json, random, sys
from pathlib import Path
sys.dont_write_bytecode = True
H = Path(__file__).resolve().parent
sys.path.insert(0, str(H.parent / "freq"))
sys.path.insert(0, str(H.parent / "pilot"))
import pole_replica as R
import pilot_gen as P

S = 10 ** 80
GENS = list(range(1, 850, 2))
ROWS = [851, 1023, 1535, 2047]
COLS, CHUNK, WIDTH = 43, 64, 10 ** 12

i = lambda z: str(z) if z >= 0 else f"({z})"
B = lambda b: f"⟨{i(b[0])}, {i(b[1])}⟩"
HEAD = "namespace CRALP.Block\nopen CRALP.Pilot CRALP.Freq\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n\n"


def main(out):
    out = Path(out)
    freq, boxes = {}, {}
    for j in GENS + ROWS:
        v, a, t, ok1 = R.freq(True, j)
        bd, cd, ok2 = R.diag(True, j)
        bp, cp, ok3 = R.pole(True, j)
        assert ok1 and ok2 and ok3
        freq[j] = (v, a, t)
        boxes[j] = (bd, cd, bp, cp)
    allj = GENS + ROWS
    chunks = [allj[k:k + CHUNK] for k in range(0, len(allj), CHUNK)]
    for n, ch in enumerate(chunks):
        text = "import FreqAllCore\n" + HEAD
        for j in ch:
            v, a, t = freq[j]
            text += f"def f{j} : Freq := ⟨{B(v)}, {B(a)}, {B(t)}⟩\n"
        for j in ch:
            bd, cd, bp, cp = boxes[j]
            text += (f"theorem ok{j} : allCheck true {j} f{j}.v f{j}.a f{j}.t\n    {B(bd)} {B(cd)}\n"
                     f"    {B(bp)} {B(cp)} = true := by\n  decide +kernel\n")
        (out / f"BlockFreq{n}.lean").write_text(text + "end CRALP.Block\n")

    rng = random.Random(1130)
    Q = {j: [rng.randrange(-S, S) for _ in range(COLS)] for j in GENS}
    data = "".join(f"import BlockFreq{n}\n" for n in range(len(chunks))) + "import BlockCore\n" + HEAD
    data += "".join(f"def q{j} : List Int := [{','.join(map(i, Q[j]))}]\n" for j in GENS)
    data += "def gens : List (Freq × List Int) :=\n  [" + ", ".join(f"(f{j}, q{j})" for j in GENS) + "]\n"
    data += f"def idx : List Nat := [{', '.join(map(str, GENS))}]\n"
    data += f"def zeros : List Int := [{', '.join('0' for _ in range(COLS))}]\n"
    (out / "BlockData.lean").write_text(data + "end CRALP.Block\n")

    widest = 0
    info = {}
    for row in ROWS:
        rs, cs = [0] * COLS, [0] * COLS
        for j in GENS:
            f = (freq[j][0], freq[j][1], freq[j][2])
            r, c = P.entry(f, freq[row])
            widest = max(widest, r[1] - r[0], c[1] - c[0])
            for k in range(COLS):
                rs[k] += r[0] * Q[j][k]
                cs[k] += c[0] * Q[j][k]
        info[row] = (rs, cs)
    assert widest <= WIDTH, widest
    lst = lambda v: "[" + ", ".join(map(i, v)) + "]"
    for row in ROWS:
        rs, cs = info[row]
        text = "import BlockData\n" + HEAD
        text += f"def rs{row} : List Int := {lst(rs)}\ndef cs{row} : List Int := {lst(cs)}\n"
        text += (f"theorem row{row} : sameRow (contract {WIDTH} f{row} gens zeros zeros true) rs{row} cs{row}\n"
                 "    = true := by\n  decide +kernel\n")
        (out / f"BlockRow{row}.lean").write_text(text + "end CRALP.Block\n")

    # the end-to-end theorem, with no hypothesis left
    (out / "BlockUse.lean").write_text(build_use(chunks))
    (out / "block-info.json").write_text(json.dumps(
        {"rows": ROWS, "generators": len(GENS), "columns": COLS, "freq_modules": len(chunks),
         "frequencies": len(allj), "width_allowed": WIDTH, "widest_entry": widest}, indent=1) + "\n")
    print("block: widest entry", widest, "units;", len(chunks), "frequency modules")


def build_use(chunks):
    t = ("import BlockSound\n" + "".join(f"import BlockRow{r}\n" for r in ROWS) +
         "\n/-! The block with no hypothesis left: every frequency box comes from its kernel check. -/\n\n" +
         HEAD + "open Finset\nopen scoped BigOperators\n\n")
    for ch in chunks:
        for j in ch:
            t += (f"lemma bx{j} : Boxes true {j} f{j} :=\n"
                  f"  (all_sound true {j} (by norm_num) _ _ _ _ _ _ _ ok{j}).1\n")
    # build the list relation in pieces of 32 so that no single proof term is deep
    pieces = [GENS[k:k + 32] for k in range(0, len(GENS), 32)]
    for n, p in enumerate(pieces):
        rest = f"(L := L) (I := I) (h : List.Forall₂ (Gen true row 43) L I)"
        cons = "h"
        for j in reversed(p):
            cons = f"(List.Forall₂.cons ⟨hr {j} (by norm_num), bx{j}, rfl⟩ {cons})"
        t += (f"\nlemma piece{n} (row : ℕ) (hr : ∀ j : ℕ, j ≤ 849 → j ≠ row)\n"
              f"    {{L : List (Freq × List Int)}} {{I : List ℕ}} (h : List.Forall₂ (Gen true row 43) L I) :\n"
              "    List.Forall₂ (Gen true row 43)\n"
              f"      ([{', '.join(f'(f{j}, q{j})' for j in p)}] ++ L)\n"
              f"      ([{', '.join(map(str, p))}] ++ I) :=\n  {cons}\n")
    chain = "List.Forall₂.nil"
    for n in reversed(range(len(pieces))):
        chain = f"(piece{n} row hr {chain})"
    t += ("\nlemma gens_ok (row : ℕ) (hr : ∀ j : ℕ, j ≤ 849 → j ≠ row) :\n"
          f"    List.Forall₂ (Gen true row 43) gens idx :=\n  {chain}\n\n")
    for row in ROWS:
        t += (f"theorem block{row} (n : ℕ) :\n"
              f"    |(∑ k : Fin gens.length, rx true (idx.getD k 0) {row} * ((gens[k]).2.getD n 0 : ℝ)) * gS\n"
              f"        - (rs{row}.getD n 0 : ℝ)|\n"
              f"      ≤ ({WIDTH}:ℝ) * ∑ k : Fin gens.length, |((gens[k]).2.getD n 0 : ℝ)|\n"
              f"    ∧ |(∑ k : Fin gens.length, cx true (idx.getD k 0) {row} * ((gens[k]).2.getD n 0 : ℝ)) * gS\n"
              f"        - (cs{row}.getD n 0 : ℝ)|\n"
              f"      ≤ ({WIDTH}:ℝ) * ∑ k : Fin gens.length, |((gens[k]).2.getD n 0 : ℝ)| := by\n"
              f"  have c := row{row}\n"
              "  unfold sameRow at c\n"
              "  simp only [Bool.and_eq_true, decide_eq_true_eq] at c\n"
              "  obtain ⟨⟨c1, c2⟩, c3⟩ := c\n"
              f"  have run : contract {WIDTH} f{row} gens zeros zeros true = (rs{row}, cs{row}, true) :=\n"
              "    Prod.ext c2 (Prod.ext c3 c1)\n"
              f"  have h := (contract_sound true {row} 43 {WIDTH} f{row} bx{row} gens idx\n"
              f"    (gens_ok {row} (fun j hj => by omega)) zeros zeros true (by rfl) (by rfl) _ _ run).2 n\n"
              "  have z : zeros.getD n 0 = 0 := by\n"
              "    have e : zeros = List.replicate 43 (0:ℤ) := by rfl\n"
              "    rw [e, List.getD_eq_getElem?_getD, List.getElem?_replicate]\n"
              "    split <;> rfl\n"
              "  rw [z] at h\n"
              "  simpa only [Int.cast_zero, sub_zero, Int.cast_ofNat] using h\n\n")
    t += "end CRALP.Block\n\n" + "".join(f"#print axioms CRALP.Block.block{r}\n" for r in ROWS)
    return t


if __name__ == "__main__":
    main(sys.argv[1])
