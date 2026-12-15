"""Specialize pinned overlap renderers only for the end of weight batch 000."""
import hashlib
import inspect
import json
import sys
from pathlib import Path

from tail_fifteen_mode_coverage_audit import PINS
from tail_bulk_plan import canonical

LINKS = {
    "OVERLAP_LOW": ("overlaplow", "Low"),
    "TAILLOW": ("taillow", "Low"),
    "TAILCORR": ("tailcorr", "Corr"),
    "TAILPOLE": ("tailpole", "Pole"),
    "TAILRESPONSE": ("tailresponse", "Response"),
    "TAILQ": ("tailq", "Q"),
    "RESPONSE": ("responses", "Response"),
    "RESIDUAL": ("residuals", "Residual"),
}


def renderer(stage):
    stem = {"prefix": "weighted_prefix", "gram": "gram_pilot"}.get(stage, stage)
    path = Path(__file__).with_name(f"tailoverlap_batch3_{stem}_gen.py")
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != PINS[stage][2]:
        raise ValueError("template drift")
    if data.count(b"range(10, 14)") != 2:
        raise ValueError("unexpected selector")
    return path, data.replace(b"range(10, 14)", b"range(14, 17)")


def generate(stage, plan, args):
    if not __debug__:
        raise RuntimeError("assertions required")
    canonical(plan)
    sector = plan["sector"]
    batch = plan["batches"][0]
    modes = batch["modes"][13:]
    assert batch["kind"] == "overlap"
    assert modes == ([115, 117, 119] if sector == "1" else [114, 116, 118])
    path, data = renderer(stage)
    scope = {"__file__": str(path), "__name__": "boundary_template"}
    exec(compile(data, str(path), "exec"), scope)
    render = scope["generate_one"]
    for j in modes:
        bound = inspect.signature(render).bind(*args, j).arguments
        assert hashlib.sha256(bound["source"].read_bytes()).hexdigest() == plan["input_sha256"]
        for key, (parameter, stem) in LINKS.items():
            if key in scope:
                target = bound[parameter] / f"S{sector}TailOverlap{stem}{j}.lean"
                scope[key] = {sector: {str(j): hashlib.sha256(target.read_bytes()).hexdigest()}}
        render(*args, j)


if __name__ == "__main__":
    generate(sys.argv[1], json.loads(Path(sys.argv[2]).read_bytes()), list(map(Path, sys.argv[3:])))
