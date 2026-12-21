#!/usr/bin/env python3
"""Read-only AP3/AQ2 -> Lean Frame index preflight. Does NOT prove Checks.

Runs on authenticated Git blobs committed in custody; uses exact rational arithmetic.
This validates indexing and packet consistency, not physical formulas or PSD claims.
"""
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.set_int_max_str_digits(0)
ROOT = Path(__file__).resolve().parents[2]
AP = ROOT / "custody/cr-alp-123ap3-high-precision/result.json"
AQ = ROOT / "custody/cr-alp-123aq2-frozen-response/result.json"
EXPECTED = {
    "ap3": ("87af65fd9bb57ef6ecc2ad2276635a6ab4ad9508",
            "4b5e879c5a19958c0192bc9f127b3983565309663bbf926d4a51f1660fbca222"),
    "aq2": ("beb5ae38d812634ca4deab6cbb5210719e3bde53",
            "daafe6fb527d6e4cc0a9322bbc1ea8555b502192b826bacefda4a3839b918261"),
}


def authenticated(path, expected):
    raw = path.read_bytes()
    header = b"blob " + str(len(raw)).encode() + b"\0"
    assert hashlib.sha1(header + raw).hexdigest() == expected[0], path
    assert hashlib.sha256(raw).hexdigest() == expected[1], path
    return json.loads(raw)


def matrix_shape(m, n):
    assert len(m) == n
    assert all(len(row) == n for row in m)


def sector_check(k, a, b):
    parity = int(k)
    n = 43 if parity == 1 else 42
    bank_n = 382 if parity == 1 else 383
    low = list(range(parity, 86, 2))
    bank = list(range(86 + (parity == 1), 851, 2))
    prefix = list(range(86 + (parity == 1), 2049, 2))

    assert len(low) == n and len(bank) == bank_n
    assert a["dimension"] == b["dimension"] == n
    assert sorted(map(int, a["low_trial_coordinates"])) == low
    assert sorted(map(int, a["corrected_tail_coordinates"])) == bank
    assert [int(row[0]) for row in a["prefix_intervals"]] == prefix
    assert [int(row[0]) for row in b["prefix_mid_radius"]] == prefix
    assert len(b["tail_receipts"]) == n
    matrix_shape(b["corrected_energy_lower"], n)
    matrix_shape(b["prefix_inverse_gram_upper"], n)
    assert all(len(row[1]) == n for row in b["prefix_mid_radius"])
    assert b["prefix_overlap_checks"] == len(prefix) * n
    assert b["moment_overlap_checks"] == 96 * n
    assert a["classification"] == "FROZEN_TRIAL_DIRECT_REPLAY_PASS"
    assert b["classification"] == "DIRECT_RESPONSE_AUDIT_PASS"
    assert (a["E"], a["U"], a["rho_upper"]) == (b["E"], b["U"], b["rho_upper"])
    assert 0 < Fraction(a["U"]) < Fraction(a["E"])
    assert 0 < Fraction(b["rho_upper"]) < 1
    assert 0 < Fraction(a["loss_over_E_upper"]) < 1
    assert Fraction(a["loss_over_E_upper"]) == Fraction(b["loss_over_E_upper"])

    print(f"PASS source packet sector {k}: low={n}, bank={bank_n}, "
          f"prefix={len(prefix)}, moment={96*n}, rho={b['rho_upper']}")
    return {"sector": k, "low": n, "bank": bank_n, "prefix": len(prefix)}


if __name__ == "__main__":
    ap = authenticated(AP, EXPECTED["ap3"])
    aq = authenticated(AQ, EXPECTED["aq2"])
    assert ap["status"] == "CONDITIONAL_FROZEN_TRIAL_DIRECT_REPLAY"
    assert aq["status"] == "CONDITIONAL_DIRECT_RESPONSE_AUDIT"
    assert set(ap["sectors"]) == set(aq["sectors"]) == {"1", "2"}
    rows = [sector_check(k, ap["sectors"][k], aq["sectors"][k]) for k in ("1", "2")]
    assert sum(r["prefix"] for r in rows) == 1963
    print("PASS_AP3_AQ2_SOURCE_INDEX_PREFLIGHT; NOT_LEAN_CHECKS_CLOSURE")
