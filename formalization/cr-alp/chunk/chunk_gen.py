#!/usr/bin/env python3
"""Write the chunked version of the representative block.

The frequency values sit in their own module, so frequency chunks and row chunks do not depend on
each other. A join job links the chunk results without rechecking them. Column values are the same
arbitrary seeded integers as in the block test.

  chunk_gen.py OUT
"""
import json, random, sys
from pathlib import Path
sys.dont_write_bytecode = True
H = Path(__file__).resolve().parent
for d in ("freq", "pilot", "block"):
    sys.path.insert(0, str(H.parent / d))
import pole_replica as R
import pilot_gen as P
import block_gen as G

S, GENS, COLS, WIDTH = G.S, G.GENS, G.COLS, G.WIDTH
ROWS = [851, 1023, 1535, 2047] + [901 + 56 * k for k in range(20)]
FREQ_MODULES = 8
LINKS = {"LinkK2": 2, "LinkK4": 4}                # join size probes: bx lemmas only
JOINS = {"Join4": ROWS[:4], "Join8": ROWS[4:12], "Join12": ROWS[12:]}

i, B, HEAD = G.i, G.B, G.HEAD
END = "end CRALP.Block\n"


def bx_lemmas(js):
    return "".join(f"lemma bx{j} : Boxes true {j} f{j} :=\n"
                   f"  (all_sound true {j} (by norm_num) _ _ _ _ _ _ _ ok{j}).1\n" for j in js)


def gens_ok():
    pieces = [GENS[k:k + 32] for k in range(0, len(GENS), 32)]
    t = ""
    for n, p in enumerate(pieces):
        cons = "h"
        for j in reversed(p):
            cons = f"(List.Forall₂.cons ⟨hr {j} (by norm_num), bx{j}, rfl⟩ {cons})"
        t += (f"\nlemma piece{n} (row : ℕ) (hr : ∀ j : ℕ, j ≤ 849 → j ≠ row)\n"
              "    {L : List (Freq × List Int)} {I : List ℕ} (h : List.Forall₂ (Gen true row 43) L I) :\n"
              "    List.Forall₂ (Gen true row 43)\n"
              f"      ([{', '.join(f'(f{j}, q{j})' for j in p)}] ++ L)\n"
              f"      ([{', '.join(map(str, p))}] ++ I) :=\n  {cons}\n")
    chain = "List.Forall₂.nil"
    for n in reversed(range(len(pieces))):
        chain = f"(piece{n} row hr {chain})"
    return t + ("\nlemma gens_ok (row : ℕ) (hr : ∀ j : ℕ, j ≤ 849 → j ≠ row) :\n"
                f"    List.Forall₂ (Gen true row 43) gens idx :=\n  {chain}\n\n")


def row_theorem(row):
    use = G.build_use([[]])          # reuse the block test's end-to-end theorem text
    start = use.index(f"theorem block{G.ROWS[0]} ")
    stop = use.index(f"theorem block{G.ROWS[1]} ")
    return use[start:stop].replace(str(G.ROWS[0]), str(row))


def main(out):
    out = Path(out)
    assert len(set(ROWS)) == len(ROWS) and all(r % 2 == 1 and 851 <= r <= 2047 for r in ROWS)
    allj = GENS + ROWS
    freq, boxes = {}, {}
    for j in allj:
        v, a, t, ok1 = R.freq(True, j)
        bd, cd, ok2 = R.diag(True, j)
        bp, cp, ok3 = R.pole(True, j)
        assert ok1 and ok2 and ok3
        freq[j], boxes[j] = (v, a, t), (bd, cd, bp, cp)

    (out / "BlockVal.lean").write_text("import FreqAllCore\n" + HEAD + "".join(
        "def f%d : Freq := ⟨%s, %s, %s⟩\n" % ((j,) + tuple(map(B, freq[j]))) for j in allj) + END)

    size = -(-len(allj) // FREQ_MODULES)
    chunks = [allj[k:k + size] for k in range(0, len(allj), size)]
    assert len(chunks) == FREQ_MODULES
    for n, ch in enumerate(chunks):
        text = "import BlockVal\nimport FreqAllCore\n" + HEAD
        for j in ch:
            bd, cd, bp, cp = boxes[j]
            text += (f"theorem ok{j} : allCheck true {j} f{j}.v f{j}.a f{j}.t\n    {B(bd)} {B(cd)}\n"
                     f"    {B(bp)} {B(cp)} = true := by\n  decide +kernel\n")
        (out / f"BlockFreq{n}.lean").write_text(text + END)

    rng = random.Random(1130)
    Q = {j: [rng.randrange(-S, S) for _ in range(COLS)] for j in GENS}
    data = "import BlockVal\nimport BlockCore\n" + HEAD
    data += "".join(f"def q{j} : List Int := [{','.join(map(i, Q[j]))}]\n" for j in GENS)
    data += "def gens : List (Freq × List Int) :=\n  [" + ", ".join(f"(f{j}, q{j})" for j in GENS) + "]\n"
    data += f"def idx : List Nat := [{', '.join(map(str, GENS))}]\n"
    data += f"def zeros : List Int := [{', '.join('0' for _ in range(COLS))}]\n"
    (out / "BlockData.lean").write_text(data + END)

    widest = 0
    lst = lambda v: "[" + ", ".join(map(i, v)) + "]"
    for row in ROWS:
        rs, cs = [0] * COLS, [0] * COLS
        for j in GENS:
            r, c = P.entry(freq[j], freq[row])
            widest = max(widest, r[1] - r[0], c[1] - c[0])
            for k in range(COLS):
                rs[k] += r[0] * Q[j][k]
                cs[k] += c[0] * Q[j][k]
        (out / f"BlockRow{row}.lean").write_text(
            "import BlockData\n" + HEAD + f"def rs{row} : List Int := {lst(rs)}\ndef cs{row} : List Int := {lst(cs)}\n"
            f"theorem row{row} : sameRow (contract {WIDTH} f{row} gens zeros zeros true) rs{row} cs{row}\n"
            "    = true := by\n  decide +kernel\n" + END)
    assert widest <= WIDTH, widest

    intro = HEAD + "open Finset\nopen scoped BigOperators\n\n"
    freq_imports = lambda k: "".join(f"import BlockFreq{n}\n" for n in range(k))
    audits = {}
    for name, k in LINKS.items():
        js = [j for ch in chunks[:k] for j in ch]
        (out / f"{name}.lean").write_text("import BlockSound\n" + freq_imports(k) + "\n" + intro
                                           + bx_lemmas(js) + END + f"\n#print axioms CRALP.Block.bx{js[-1]}\n")
        audits[name] = 1
    (out / "BlockLink.lean").write_text("import BlockSound\nimport BlockData\n" + freq_imports(FREQ_MODULES) + "\n"
                                        + intro + bx_lemmas(allj) + gens_ok() + END
                                        + "\n#print axioms CRALP.Block.gens_ok\n")
    audits["BlockLink"] = 1
    for name, rows in JOINS.items():
        (out / f"{name}.lean").write_text(
            "import BlockLink\n" + "".join(f"import BlockRow{r}\n" for r in rows) + "\n" + intro
            + "".join(map(row_theorem, rows)) + END + "".join(f"\n#print axioms CRALP.Block.block{r}" for r in rows) + "\n")
        audits[name] = len(rows)

    FQ = [f"BlockFreq{n}" for n in range(FREQ_MODULES)]
    RW = [f"BlockRow{r}" for r in ROWS]
    info = {"rows": ROWS, "generators": len(GENS), "columns": COLS, "frequencies": len(allj),
            "width_allowed": WIDTH, "widest_entry": widest,
            "chunks": {"f0": FQ[:4], "f1": FQ[4:], "r0": RW[:12], "r1": RW[12:]},
            "parallel_test": ["f0", "r0"], "audits": audits,
            "link_frequencies": {**{n: sum(map(len, chunks[:k])) for n, k in LINKS.items()}, "BlockLink": len(allj)},
            "join_rows": {n: len(r) for n, r in JOINS.items()}}
    (out / "chunk-info.json").write_text(json.dumps(info, indent=1) + "\n")
    print("chunk: widest entry", widest, "units;", len(allj), "frequencies;", len(ROWS), "rows")


if __name__ == "__main__":
    main(sys.argv[1])
