#!/usr/bin/env python3
"""Export the frozen CR-ALP input and plan independent frequency/row jobs.

Usage: driver_gen.py DATA.json OUTPUT [--slice N] [--freq-chunk N] [--row-chunk N]

DATA.json is the output of research/CR-ALP_checks_dryrun_export.py at grid 10^80.
This program does not supply enclosures or turn the Python dry run into a proof.
The generated files are input literals and an explicit work manifest. No generated
source belongs in git; run this in a disposable output directory.
"""

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

GRID = 80
INT = re.compile(r"-?(?:0|[1-9][0-9]*)\Z")


def integer(value, where):
    if not isinstance(value, str) or not INT.fullmatch(value):
        raise ValueError(f"{where}: expected a decimal integer string")
    return int(value)


def vector(value, n, where):
    if not isinstance(value, list) or len(value) != n:
        raise ValueError(f"{where}: expected {n} entries")
    return [integer(x, f"{where}[{i}]") for i, x in enumerate(value)]


def matrix(value, rows, cols, where):
    if not isinstance(value, list) or len(value) != rows:
        raise ValueError(f"{where}: expected {rows} rows")
    return [vector(row, cols, f"{where}[{i}]") for i, row in enumerate(value)]


def chunks(values, size):
    return [values[i:i + size] for i in range(0, len(values), size)]


def literal(values):
    return "[" + ", ".join(str(x) for x in values) + "]"


def module(name, body):
    return ("set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n"
            "namespace CRALP.Driver\n" + body + "\nend CRALP.Driver\n")


def box(value):
    return "⟨" + ", ".join(str(x) if x >= 0 else f"({x})" for x in value) + "⟩"


def load(path):
    raw = path.read_bytes()
    obj = json.loads(raw)
    if not isinstance(obj, dict):
        raise ValueError("input must be a JSON object")
    sector = obj.get("sector")
    if sector not in ("1", "2") or obj.get("grid_digits") != GRID:
        raise ValueError("sector must be '1' or '2', with grid_digits = 80")
    even = sector == "1"
    low, bank = obj.get("low"), obj.get("bank")
    if not isinstance(low, list) or not isinstance(bank, list):
        raise ValueError("low and bank must be integer lists")
    n, N = (43, 382) if even else (42, 383)
    if len(low) != n or len(bank) != N:
        raise ValueError(f"expected {n} low modes and {N} bank modes")
    for label, seq in (("low", low), ("bank", bank)):
        if any(type(j) is not int or j < 1 or j > 2048 or j % 2 != (1 if even else 0) for j in seq):
            raise ValueError(f"{label}: invalid frequency or parity")
        if len(set(seq)) != len(seq) or seq != sorted(seq):
            raise ValueError(f"{label}: frequencies must be unique and sorted")
    if set(low) & set(bank):
        raise ValueError("low and bank overlap")
    if bank[-1] > 850:
        raise ValueError("bank exceeds frequency 850")
    Q = matrix(obj.get("Q"), N, n, "Q")
    q = vector(obj.get("q"), N, "q")
    d = vector(obj.get("d"), n, "d")
    lam = vector(obj.get("lam"), n, "lam")
    W = matrix(obj.get("W"), n, n, "W")
    mu = integer(obj.get("mu"), "mu")
    # Exported decimal inputs are fixed-grid numbers. Plausibility alone is not provenance.
    data = dict(Q=Q, q=q, d=d, lam=lam, W=W, mu=mu)
    return sector, low, bank, data, hashlib.sha256(raw).hexdigest()


def write(out, name, contents, hashes):
    dest = out / name
    dest.write_text(contents)
    hashes[name] = hashlib.sha256(dest.read_bytes()).hexdigest()


def generate(source, out, slice_count, freq_size, row_size, compute=False, check_frequencies=None):
    sector, low, bank, data, source_hash = load(source)
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError("output directory must be empty: generated modules must not mix across runs")
    even = sector == "1"
    tail = [j for j in range(86 if not even else 87, 2049, 2) if j not in low]
    if len(tail) != (981 if even else 982):
        raise ValueError("tail coverage changed")
    # Every low row, every tail row, and the pole row are required by Checks.
    all_rows = sorted(set(low) | set(tail))
    if len(all_rows) != 1024:
        raise ValueError("expected exactly 1024 mode rows")
    rows = all_rows if slice_count is None else all_rows[:slice_count]
    frequencies = sorted(set(low) | set(bank) | set(rows))
    hashes = {}
    s = f"S{sector}"
    write(out, f"{s}Index.lean", module(s, "\n".join([
        f"def {s}Even : Bool := {'true' if even else 'false'}",
        f"def {s}Low : List Nat := {literal(low)}",
        f"def {s}Bank : List Nat := {literal(bank)}",
        f"def {s}Rows : List Nat := {literal(rows)}",
        f"def {s}Tail : List Nat := {literal(tail)}",
        f"def {s}QGrid : Nat := 10 ^ {GRID}",
    ])), hashes)
    # Keep Q and W in separate files; each data chunk has its own bounded elaboration cost.
    for kind, values, size in (("Q", data["Q"], row_size), ("W", data["W"], row_size)):
        for i, part in enumerate(chunks(values, size)):
            start = i * size
            body = "\n".join(f"def {s}{kind}{start + k} : List Int := {literal(row)}"
                             for k, row in enumerate(part))
            write(out, f"{s}{kind}{i:03}.lean", module(s, body), hashes)
    body = "\n".join(f"def {s}{key} : List Int := {literal(data[key])}"
                     for key in ("q", "d", "lam"))
    write(out, f"{s}Vectors.lean", module(s, body + f"\ndef {s}mu : Int := {data['mu']}"), hashes)
    computation = {}
    checked = []
    if compute:
        # Use the same integer replicas as the existing proved FreqAllCore and BlockCore pilots.
        root = Path(__file__).resolve().parent.parent
        for sub in ("freq", "pilot"):
            sys.path.insert(0, str(root / sub))
        import pole_replica as replica
        import pilot_gen as pilot

        e = sector == "1"
        values, entries = {}, {}
        for j in frequencies:
            v, a, th, ok1 = replica.freq(e, j)
            bd, cd, ok2 = replica.diag(e, j)
            bp, cp, ok3 = replica.pole(e, j)
            if not (ok1 and ok2 and ok3):
                raise ValueError(f"frequency {j}: integer replica check failed")
            values[j] = (v, a, th)
            entries[j] = (bd, cd, bp, cp)
        value_body = "\n".join(f"def {s}v{j} : CRALP.Pilot.Freq := "
                               f"⟨{', '.join(map(box, values[j]))}⟩"
                               for j in frequencies)
        write(out, f"{s}Values.lean", "import FreqAllCore\n" + module(s, value_body), hashes)
        if check_frequencies is None or check_frequencies >= len(frequencies):
            checked = frequencies
        elif check_frequencies == 1:
            checked = [frequencies[0]]
        else:
            checked = sorted({frequencies[k * (len(frequencies) - 1) // (check_frequencies - 1)]
                              for k in range(check_frequencies)})
        for i, group in enumerate(chunks(checked, freq_size)):
            body = []
            for j in group:
                bd, cd, bp, cp = entries[j]
                body.append(f"theorem {s}freq{j} : CRALP.Freq.allCheck "
                            f"{'true' if e else 'false'} {j} {s}v{j}.v {s}v{j}.a {s}v{j}.t "
                            f"{box(bd)} {box(cd)} {box(bp)} {box(cp)} = true := by\n"
                            "  decide +kernel")
            write(out, f"{s}Freq{i:03}.lean",
                  f"import {s}Values\n" + module(s, "\n".join(body)), hashes)
        # Independent row jobs depend on the same values, but not on frequency proofs.
        bank_rows = []
        for b, j in enumerate(bank):
            bank_rows.append(f"def {s}q{j} : List Int := {literal(data['Q'][b])}")
        bank_rows += [f"def {s}zeros : List Int := {literal([0] * len(low))}"]
        write(out, f"{s}Bank.lean", f"import {s}Values\nimport BlockCore\n" +
              module(s, "\n".join(bank_rows)), hashes)
        widest = 0
        for j in rows:
            off = [b for b in bank if b != j]
            rs, cs = [0] * len(low), [0] * len(low)
            for b in off:
                r, c = pilot.entry(values[min(b, j)], values[max(b, j)])
                widest = max(widest, r[1] - r[0], c[1] - c[0])
                for k, qk in enumerate(data['Q'][bank.index(b)]):
                    rs[k] += r[0] * qk
                    cs[k] += c[0] * qk
            width = 10**12
            if widest > width:
                raise ValueError(f"row {j}: entry width {widest} exceeds {width}")
            items = "[" + ", ".join(f"({s}v{b}, {s}q{b})" for b in off) + "]"
            body = (f"def {s}off{j} : List (CRALP.Pilot.Freq × List Int) := {items}\n"
                    f"def {s}rs{j} : List Int := {literal(rs)}\n"
                    f"def {s}cs{j} : List Int := {literal(cs)}\n"
                    f"theorem {s}row{j} : CRALP.Block.sameRow "
                    f"(CRALP.Block.contract {width} {s}v{j} {s}off{j} {s}zeros {s}zeros "
                    f"true) {s}rs{j} {s}cs{j} = true := by\n"
                    "  decide +kernel")
            write(out, f"{s}Row{j}.lean", f"import {s}Bank\n" + module(s, body), hashes)
        # Analytic attachment: the sampled pilot explicitly retains generator-box hypotheses.
        for j in rows:
            off = [b for b in bank if b != j]
            flag = "true" if e else "false"
            n = len(low)
            idx = f"{s}offIdx{j}"
            body = [f"def {idx} : List Nat := {literal(off)}"]
            imports = ["import BlockSound", f"import {s}Row{j}"]
            imports += [f"import {s}Freq{k:03}" for k, group in enumerate(chunks(checked, freq_size))
                        if j in group]
            if j in checked:
                body += [f"theorem {s}targetBox{j} : CRALP.Pilot.Boxes {flag} {j} {s}v{j} :=",
                         f"  (CRALP.Freq.all_sound {flag} {j} (by norm_num) _ _ _ _ _ _ _ {s}freq{j}).1"]
            target = f"{s}targetBox{j}" if j in checked else "hg"
            hyp = "" if j in checked else f" (hg : CRALP.Pilot.Boxes {flag} {j} {s}v{j})"
            body += [
                f"theorem {s}rowSound{j}{hyp}",
                f"    (hgen : List.Forall₂ (CRALP.Block.Gen {flag} {j} {n}) {s}off{j} {idx})",
                "    (k : Nat) :",
                f"    |(∑ i : Fin {s}off{j}.length, CRALP.Block.rx {flag} ({idx}.getD i 0) {j} * (({s}off{j}[i]).2.getD k 0 : ℝ)) * CRALP.Pilot.gS",
                f"        - ({s}rs{j}.getD k 0 : ℝ)| ≤ ({width}:ℝ) * ∑ i : Fin {s}off{j}.length, |(({s}off{j}[i]).2.getD k 0 : ℝ)|",
                f"    ∧ |(∑ i : Fin {s}off{j}.length, CRALP.Block.cx {flag} ({idx}.getD i 0) {j} * (({s}off{j}[i]).2.getD k 0 : ℝ)) * CRALP.Pilot.gS",
                f"        - ({s}cs{j}.getD k 0 : ℝ)| ≤ ({width}:ℝ) * ∑ i : Fin {s}off{j}.length, |(({s}off{j}[i]).2.getD k 0 : ℝ)| := by",
                f"  have c := {s}row{j}",
                "  unfold CRALP.Block.sameRow at c",
                "  simp only [Bool.and_eq_true, decide_eq_true_eq] at c",
                "  obtain ⟨⟨c1, c2⟩, c3⟩ := c",
                f"  have run : CRALP.Block.contract {width} {s}v{j} {s}off{j} {s}zeros {s}zeros true = ({s}rs{j}, {s}cs{j}, true) :=",
                "    Prod.ext c2 (Prod.ext c3 c1)",
                f"  have h := (CRALP.Block.contract_sound {flag} {j} {n} {width} {s}v{j} {target} {s}off{j} {idx}",
                f"    hgen {s}zeros {s}zeros true (by rfl) (by rfl) _ _ run).2 k",
                f"  have z : {s}zeros.getD k 0 = 0 := by",
                f"    have eq : {s}zeros = List.replicate {n} (0:ℤ) := by rfl",
                "    rw [eq, List.getD_eq_getElem?_getD, List.getElem?_replicate]",
                "    split <;> rfl",
                "  rw [z] at h",
                "  simpa only [Int.cast_zero, sub_zero, Int.cast_ofNat] using h",
            ]
            write(out, f"{s}RowSound{j}.lean", "\n".join(imports) + "\nopen scoped BigOperators\n" +
                  module(s, "\n".join(body)) +
                  f"\n#print axioms CRALP.Driver.{s}rowSound{j}\n", hashes)
        # Discharge the list relation in bounded pieces only when every required
        # frequency has a kernel-check source. No sampled certificate is promoted.
        complete_rows = []
        for j in rows:
            off = [b for b in bank if b != j]
            if not set(off + [j]).issubset(checked):
                continue
            flag = "true" if e else "false"
            n = len(low)
            rel = f"CRALP.Block.Gen {flag} {j} {n}"
            imports = [f"import {s}RowSound{j}"]
            imports += [f"import {s}Freq{k:03}" for k, group in enumerate(chunks(checked, freq_size))
                        if set(group).intersection(off)]
            body = []
            for b in off:
                body += [f"private theorem {s}genBox{j}_{b} : CRALP.Pilot.Boxes {flag} {b} {s}v{b} :=",
                         f"  (CRALP.Freq.all_sound {flag} {b} (by norm_num) _ _ _ _ _ _ _ {s}freq{b}).1"]
            parts = chunks(off, 32)
            for k, part in enumerate(parts):
                chain = "h"
                for b in reversed(part):
                    chain = f"(List.Forall₂.cons ⟨(by decide), {s}genBox{j}_{b}, rfl⟩ {chain})"
                pairs = "[" + ", ".join(f"({s}v{b}, {s}q{b})" for b in part) + "]"
                body += [
                    f"private theorem {s}genPiece{j}_{k}",
                    "    {L : List (CRALP.Pilot.Freq × List Int)} {I : List Nat}",
                    f"    (h : List.Forall₂ ({rel}) L I) :",
                    f"    List.Forall₂ ({rel}) ({pairs} ++ L) ({literal(part)} ++ I) :=",
                    f"  {chain}",
                ]
            chain = "List.Forall₂.nil"
            for k in reversed(range(len(parts))):
                chain = f"({s}genPiece{j}_{k} {chain})"
            body += [f"theorem {s}gensOk{j} : List.Forall₂ ({rel}) {s}off{j} {s}offIdx{j} :=",
                     f"  {chain}",
                     f"theorem {s}rowClosed{j} (k : Nat) :",
                     f"    |(∑ i : Fin {s}off{j}.length, CRALP.Block.rx {flag} ({s}offIdx{j}.getD i 0) {j} * (({s}off{j}[i]).2.getD k 0 : ℝ)) * CRALP.Pilot.gS",
                     f"        - ({s}rs{j}.getD k 0 : ℝ)| ≤ ({width}:ℝ) * ∑ i : Fin {s}off{j}.length, |(({s}off{j}[i]).2.getD k 0 : ℝ)|",
                     f"    ∧ |(∑ i : Fin {s}off{j}.length, CRALP.Block.cx {flag} ({s}offIdx{j}.getD i 0) {j} * (({s}off{j}[i]).2.getD k 0 : ℝ)) * CRALP.Pilot.gS",
                     f"        - ({s}cs{j}.getD k 0 : ℝ)| ≤ ({width}:ℝ) * ∑ i : Fin {s}off{j}.length, |(({s}off{j}[i]).2.getD k 0 : ℝ)| :=",
                     f"  {s}rowSound{j} {s}gensOk{j} k"]
            write(out, f"{s}RowClosed{j}.lean", "\n".join(imports) + "\nopen scoped BigOperators\n" +
                  module(s, "\n".join(body)) +
                  f"\n#print axioms CRALP.Driver.{s}gensOk{j}\n#print axioms CRALP.Driver.{s}rowClosed{j}\n", hashes)
            complete_rows.append(j)
        computation = {"widest_entry": widest, "entry_width": 10**12,
                       "frequency_checks": len(checked), "row_checks": len(rows),
                       "unchecked_frequencies": len(frequencies) - len(checked),
                       "closed_row_sources": complete_rows}
    freq_jobs = chunks(checked if compute else frequencies, freq_size)
    row_jobs = chunks(rows, row_size)
    manifest = {
        "source": str(source.resolve()), "source_sha256": source_hash,
        "sector": sector, "grid_digits": GRID, "slice": slice_count,
        "frequency_count": len(frequencies), "mode_row_count": len(rows),
        "pole_row_count": 1 if slice_count is None else 0,
        "tail_frequency_count": len(tail),
        "frequency_jobs": freq_jobs, "mode_row_jobs": row_jobs,
        "pole_row_job": [] if slice_count is not None else [None],
        "sum_jobs": [part for part in chunks(tail, row_size) if slice_count is None],
        "far_jobs": list(range(0, len(low), row_size)),
        "files_sha256": hashes,
        "computation": computation,
        "proof_status": ("KERNEL_CHECK_SOURCES_ONLY: frequency/row Boolean checks require compilation; "
                         "conditional row soundness sources emitted; generator boxes, sums, far tail and join remain open" if compute else
                         "INPUT_ONLY: row/sum/far enclosures and join remain to be proved"),
    }
    write(out, "manifest.json", json.dumps(manifest, indent=2) + "\n", {})
    return manifest


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--slice", type=int, dest="slice_count")
    p.add_argument("--freq-chunk", type=int, default=32)
    p.add_argument("--row-chunk", type=int, default=16)
    p.add_argument("--compute", action="store_true", help="emit frequency and mode-row checks")
    p.add_argument("--freq-check-limit", type=int,
                   help="pilot only: emit checks for a spread of this many frequencies")
    a = p.parse_args()
    if a.slice_count is not None and not 1 <= a.slice_count <= 1024:
        p.error("--slice must be in 1..1024")
    if a.freq_chunk < 1 or a.row_chunk < 1:
        p.error("chunk sizes must be positive")
    if a.freq_check_limit is not None and (not a.compute or a.freq_check_limit < 1):
        p.error("--freq-check-limit requires --compute and a positive count")
    if a.compute and a.slice_count is None:
        p.error("full --compute is reserved for the separately authorized bulk run")
    m = generate(a.source, a.out, a.slice_count, a.freq_chunk, a.row_chunk, a.compute,
                 a.freq_check_limit)
    print(json.dumps({k: m[k] for k in ("sector", "frequency_count", "mode_row_count",
                                     "pole_row_count", "source_sha256", "proof_status")}))


if __name__ == "__main__":
    main()
