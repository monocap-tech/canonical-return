#!/usr/bin/env python3
"""Plan the complete DR006 tail as disjoint, bounded frequency batches.

This is a coverage plan, not a coefficient enclosure or CR-ALP admission.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import PINS

LIMIT = 2049
DEFAULT_CHUNK = 16
OBLIGATIONS = ("inverse_weight", "response_row", "trial_residual")


def chunks(items, size):
    return [items[i:i + size] for i in range(0, len(items), size)]


def plan(source: Path, chunk_size: int):
    if not 1 <= chunk_size <= 32:
        raise ValueError("chunk size must be between 1 and 32")
    sector, low, bank, _, digest = load(source)
    if digest != PINS[sector]:
        raise ValueError("frozen source hash differs")
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    tail = list(range(2*n+s, LIMIT, 2))
    bank_set = set(bank)
    overlap = [j for j in tail if j in bank_set]
    off_bank = [j for j in tail if j not in bank_set]
    assert tail == sorted(overlap + off_bank)
    assert not set(low).intersection(tail)
    assert len(tail) == (981 if s == 1 else 982)
    assert len(overlap) == len(bank) == (382 if s == 1 else 383)
    assert len(off_bank) == 599
    assert overlap[0] == (87 if s == 1 else 86)
    assert off_bank[0] == (851 if s == 1 else 852)
    assert tail[-1] == (2047 if s == 1 else 2048)
    pilot = {"overlap": overlap[0], "off_bank": off_bank[0]}
    pilot_batches = [
        {"id": f"S{s}-pilot-{kind}", "kind": kind, "modes": [j],
         "obligations": list(OBLIGATIONS), "status": "RECEIPTS_TO_CHECK"}
        for kind, j in pilot.items()
    ]
    batches = []
    for kind, items in (("overlap", overlap), ("off_bank", off_bank)):
        remaining = items[1:]
        for index, modes in enumerate(chunks(remaining, chunk_size)):
            batches.append({"id": f"S{s}-{kind}-{index:03d}",
                            "kind": kind, "modes": modes,
                            "obligations": list(OBLIGATIONS)})
    scheduled = [j for batch in batches for j in batch["modes"]]
    assert len(scheduled) == len(set(scheduled))
    assert set(scheduled) == set(tail) - set(pilot.values())
    assert len(scheduled) == len(tail) - 2
    all_scheduled = [j for batch in pilot_batches + batches for j in batch["modes"]]
    assert len(all_scheduled) == len(set(all_scheduled)) == len(tail)
    assert set(all_scheduled) == set(tail)
    return {
        "stage": "DR006-A2.2 full-tail coverage plan",
        "sector": sector, "input_sha256": digest, "chunk_size": chunk_size,
        "limit_exclusive": LIMIT, "low_count": len(low),
        "bank_count": len(bank), "tail_count": len(tail),
        "overlap_count": len(overlap), "off_bank_count": len(off_bank),
        "pilot_modes": pilot, "pilot_batches": pilot_batches,
        "remaining_count": len(scheduled),
        "response_coefficients_required": len(tail) * n,
        "residual_coefficients_required": len(tail),
        "inverse_weights_required": len(tail),
        "batches": batches, "CR_ALP_admitted": False,
        "status": "PLAN_ONLY",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--chunk-size", type=int, default=DEFAULT_CHUNK)
    args = parser.parse_args()
    result = plan(args.source, args.chunk_size)
    if args.out.exists():
        raise FileExistsError(args.out)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k not in ("batches", "pilot_batches")},
                     sort_keys=True))
