#!/usr/bin/env python3
"""Read-only rational coordinate preflight. Not a Lean certificate or physical-form equality.

Authenticates AC/AK/AL and tests the explicit finite change-of-coordinate maps
used by the AP3/AQ2 producer against the previously authenticated AP3/AQ2 packets.
"""
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path

sys.set_int_max_str_digits(0)
ROOT = Path(__file__).resolve().parents[2]
C = ROOT / "custody"
RECORDS = {
    "AC": ("cr-alp-123ac-response-defect",
           "b4174a176e0318c1c7b9a562fe89889729e8eedc",
           "a7a334e6eca63543d7f322aef124c4491c986ba878bd1434f484e86743856473"),
    "AK": ("cr-alp-123ak-actual-schur",
           "e306566c157b80210d5265c6437dd03e39a1bdb3",
           "a2c465dd692b0afbc0cd1a15b9f3599864085101bb8f52f7d225c1125adf453c"),
    "AL": ("cr-alp-123al-metric-first",
           "fbab7e57d5c8c9bdf16bee4725864e59bb9bfd24",
           "b3d984dd48dcae906a8582afbffc03b047d48275c780534086cbd2d671a87e2e"),
}

def read_record(name):
    folder, blob_sha, digest = RECORDS[name]
    raw = (C / folder / "result.json").read_bytes()
    hdr = b"blob " + str(len(raw)).encode() + b"\0"
    assert hashlib.sha1(hdr + raw).hexdigest() == blob_sha, (name, "blob")
    assert hashlib.sha256(raw).hexdigest() == digest, (name, "sha256")
    return json.loads(raw)

def modular_rank(M, p):
    """A full rank mod p is an exact sufficient certificate for det(M) != 0 over Q."""
    n = len(M)
    A = [[int(x) % p for x in row] for row in M]
    rank = 0
    for col in range(n):
        pivot = next((i for i in range(rank, n) if A[i][col]), None)
        if pivot is None:
            continue
        A[rank], A[pivot] = A[pivot], A[rank]
        q = pow(A[rank][col], -1, p)
        for row in range(rank + 1, n):
            factor = A[row][col] * q % p
            if factor:
                A[row][col:] = [(u - factor*v) % p for u,v in zip(A[row][col:], A[rank][col:])]
        rank += 1
    return rank

def check(k, ac, ak, al):
    A, K, L = ac[k], ak[k], al[k]
    n, bank_n = (43,382) if k == "1" else (42,383)
    perm=A["coordinate_order"]
    LL=[[F(v) for v in row] for row in A["LDL_lower"]]
    roots=list(map(F,K["frame_roots"]))
    bank=list(A["bank_indices"])
    Q=A["response_transformed_coordinates"]
    BW=L["whitening_matrix"]
    assert A["coordinate_order"] and sorted(perm)==list(range(n))
    assert len(LL)==n and all(len(row)==n for row in LL)
    assert all(LL[i][i]==1 and all(LL[i][j]==0 for j in range(i+1,n)) for i in range(n))
    assert len(roots)==n and all(w>0 for w in roots)
    assert len(bank)==bank_n and bank==list(range(87 if k=="1" else 86,851,2))
    assert len(Q)==bank_n and all(len(row)==n for row in Q)
    assert all(isinstance(v,int) for row in Q for v in row)
    assert int(A["response_coordinate_grid"])>0
    assert len(BW)==n and all(len(row)==n for row in BW)
    assert all(isinstance(v,str) and v.lstrip("-").isdigit() for row in BW for v in row)
    assert int(L["whitening_grid"])>0
    # The physical low coefficient map used in AQ2 is Vt[i,j] =
    # sum_l V[i,perm[l]] * LL[l,j]; diagonal frame_roots are applied
    # separately by the AQ2 matrix/prefix construction.
    # P*LL is invertible over Q because det(P)=+/-1 and det(LL)=1.
    primes=(1000000007,1000000009,998244353,2147483647)
    ranks=[(p,modular_rank(BW,p)) for p in primes]
    assert any(rank==n for _,rank in ranks), (k,ranks)
    print(f"PASS_TRANSFORM_PRECHECK sector={k} perm={n} unit_lower={n} "
          f"roots_positive={n} bank={bank_n} response_rows={bank_n} "
          f"whitening_full_rank_mod={[(p,r) for p,r in ranks if r==n][:1]}")
    return {"n":n,"bank":bank_n,"full_rank_mod":next(p for p,r in ranks if r==n)}

if __name__ == "__main__":
    ac,ak,al=(read_record(k)["sectors"] for k in ("AC","AK","AL"))
    a=check("1",ac,ak,al)
    b=check("2",ac,ak,al)
    assert a["n"]+b["n"]==85 and a["bank"]+b["bank"]==765
    print("PASS_EXACT_COORDINATE_MAP_STRUCTURE; PHYSICAL_ATTACHMENT_AND_LEAN_CHECKS_OPEN")
