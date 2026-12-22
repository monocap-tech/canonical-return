#!/usr/bin/env python3
"""Construct independently checked exact rational inverse witnesses for AL whitening.

This is a finite arithmetic certificate only. It does not assert that the
whitening matrix equals CRALP.Checks.W, or certify physical form inequalities.
"""
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.set_int_max_str_digits(0)
ROOT = Path(__file__).resolve().parents[2]
INPUT = ROOT / "custody/cr-alp-123al-metric-first/result.json"
SHA256 = "b3d984dd48dcae906a8582afbffc03b047d48275c780534086cbd2d671a87e2e"
GIT_BLOB = "fbab7e57d5c8c9bdf16bee4725864e59bb9bfd24"


def source():
    raw = INPUT.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA256
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == GIT_BLOB
    return json.loads(raw)


def inverse_exact(a):
    n = len(a)
    aug = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(n)]
           for i, row in enumerate(a)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if aug[r][col]), None)
        if pivot is None:
            raise ArithmeticError(f"singular matrix, column {col}")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        v = aug[col][col]
        aug[col] = [x / v for x in aug[col]]
        for row in range(n):
            if row != col and aug[row][col]:
                k = aug[row][col]
                aug[row] = [x - k*y for x, y in zip(aug[row], aug[col])]
    assert all(aug[i][j] == int(i == j) for i in range(n) for j in range(n))
    return [row[n:] for row in aug]


def mat_identity(a, b, scale_a=1):
    n = len(a)
    return all(sum(Fraction(a[i][k]) * Fraction(b[k][j]) for k in range(n))
               == (scale_a if i == j else 0) for i in range(n) for j in range(n))


def main():
    data = source()
    assert set(data["sectors"]) == {"1", "2"}
    out = {"source_blob": GIT_BLOB, "source_sha256": SHA256, "scope": "AL exact inverse only", "sectors": {}}
    for k, n in [("1", 43), ("2", 42)]:
        row = data["sectors"][k]
        bg = int(row["whitening_grid"])
        a = [[int(v) for v in r] for r in row["whitening_matrix"]]
        assert bg > 0 and len(a) == n and all(len(r) == n for r in a)
        ai = inverse_exact(a)
        assert mat_identity(a, ai) and mat_identity(ai, a)
        # W = A/BG, Wi = BG*A^-1. Check both orders without rounding.
        wi = [[bg * v for v in r] for r in ai]
        assert mat_identity(a, wi, bg) and mat_identity(wi, a, bg)
        print(f"PASS_AL_EXACT_TWO_SIDED_INVERSE sector={k} n={n} grid={bg} "
              f"product_entries={n*n}")
        out["sectors"][k] = {
            "n": n, "whitening_grid": str(bg),
            "whitening_integer_matrix": [[str(x) for x in r] for r in a],
            "inverse_of_scaled_matrix": [[str(x) for x in r] for r in wi],
        }
    dest = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "native_checks_whitening_inverse.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(out, separators=(",", ":"), sort_keys=True) + "\n")
    print(f"PASS_AL_RATIONAL_INVERSE_WITNESSES file={dest} sha256="
          f"{hashlib.sha256(dest.read_bytes()).hexdigest()}")
    print("NOT_LEAN_CHECKS_WITNESS; physical frame identification open")


if __name__ == "__main__":
    main()
