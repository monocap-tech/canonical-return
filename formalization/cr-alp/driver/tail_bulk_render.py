"""Run pinned generators on a single authenticated batch in disposable storage."""
import hashlib
import inspect
import re
from pathlib import Path

from tail_bulk_plan import canonical
from tail_fifteen_mode_coverage_audit import PINS, STAGES, sha

if not __debug__:
    raise RuntimeError("assertions required")

HERE = Path(__file__).resolve().parent
OFF = {
    "tailfreq_gen.py": "55762350249dc27d0987206045002d51acfbcb8ddc78819a2f42006e216a21cc",
    "taillow_gen.py": "110c973224224768dc7a4bbad7689546309da4b03e96bbd586b82bc68a623ade",
    "tailcorr_gen.py": "258e0f2cf32b40b0557314521f2f39cc46781cc351cd8871264bf95efa64ae97",
    "tailpole_gen.py": "6f68c61f63083fbd1113151a5fe14f299aaf78e8e11bb8283a1f49a5cbcb7178",
    "tailresponse_gen.py": "bf312eb03cedea5365689cfeb6434ba605a52b662dc5d443d4af14480eef3994",
    "tailq_gen.py": "c6f8dee8c7b99d44b0a8fcc891fc527f53f0a2baa0ab674de659e3e847af67a5",
    "tailresidual_gen.py": "621136ff8dbf2a34b315c413fd594b454ccd1a8d9ff8e0a2e64ecfeaff659aba",
    "tailweighted_prefix_gen.py": "a2e1fe05b2f72adcbef63231ba5aa4bd44793e2e9ece02de7fd343310c9a100c",
    "tailgram_pilot_gen.py": "240484b4228c48e8a11ba3299fd46309a6787d3c7522144f4f6c8d5ca43503b4",
    "tail_weight_batch_gen.py": "593419df3ab8d07c01c86693a955dfe311278a7922161ae6f9781662d6c6e4af",
}
LINKS = dict(OVERLAP_LOW="low", TAILLOW="low", TAILCORR="corr", TAILPOLE="pole",
             TAILRESPONSE="response", TAILQ="q", RESPONSE="response",
             RESIDUAL="residual", WEIGHT="weight", FREQ="freq", TAILFREQ="freq")


def select(plan, key):
    canonical(plan)
    batch, = [b for b in plan["batches"] if b["id"] == key]
    return batch


def module(batch, stage, j):
    sector, kind, number = batch["id"].split("-")
    if stage == "weight":
        return sector + "TailBatch" + ("Overlap" if kind == "overlap" else "OffBank") + number
    assert j in batch["modes"]
    stem = "Freq" if stage == "freq" else STAGES[stage][4]
    return sector + ("TailOverlap" if kind == "overlap" else "Tail") + stem + str(j)


def program(batch, stage, j):
    overlap = batch["kind"] == "overlap"
    stem = {"prefix": "weighted_prefix", "gram": "gram_pilot"}.get(stage, stage)
    num = batch["id"].split("-")[-1]
    if stage == "weight":
        path = HERE / "tail_weight_batch_gen.py"
    else:
        path = HERE / (("tailoverlap_batch3_" if overlap else "tail") + stem + "_gen.py")
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == (OFF[path.name] if path.name in OFF else PINS[stage][2])
    code = raw.decode()
    if stage == "weight":
        code = code.replace("batches[0]", f"batches[{int(num)}]").replace("000\"", num+'"')
        code = code.replace("assert modes == list(range(start, start+32, 2))",
                            f"assert modes == {batch['modes']!r}")
    elif overlap:
        index = (j - (88-int(batch["id"][1]))) // 2
        assert code.count("range(10, 14)") == 2
        code = code.replace("range(10, 14)", f"range({index}, {index+1})")
        code = code.replace("TailBatchOverlap000", "TailBatchOverlap"+num)
    else:
        code, count = re.subn(r'\b850\s*\+\s*(?:s\b|int\(sector\))', str(j), code)
        assert count == 1
        if stage in ("prefix", "gram"):
            w = module(batch, "weight", None)
            code = code.replace('f"{p}TailWeight{j}"', 'f"'+w+'Weight{j}"')
            code = code.replace('f"{w}.lean"', repr(w+".lean")).replace('f"import {w}"', repr("import "+w))
    scope = dict(__file__=str(path), __name__="bulk_template")
    exec(compile(code, str(path), "exec"), scope)
    blob = hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    return scope, dict(generator_blob=blob, generator_sha256=digest,
                       specialized_sha256=hashlib.sha256(code.encode()).hexdigest())


def render(plan_path, plan, key, stage, j, temp, out):
    batch = select(plan, key)
    s = plan["sector"]
    assert plan_path.read_bytes() == canonical(plan)
    src = temp / "replay" / "out" / f"data{s}.json"
    assert sha(src) == plan["input_sha256"]
    name = module(batch, stage, j)
    scope, meta = program(batch, stage, j)
    deps = {}
    if stage == "weight":
        assert j is None
        scope["generate"](plan_path, batch["kind"], out)
    else:
        overlap = batch["kind"] == "overlap"
        fn = scope["generate_one" if overlap else "generate"]
        for symbol, dep in LINKS.items():
            if symbol in scope:
                target = module(batch, dep, j)
                value = deps[target] = sha(out / (target+".lean"))
                scope[symbol] = {s: {str(j): value} if overlap and dep != "weight" else value}
        args = dict(source=src, root=temp/"closure"/("sector"+s), j=j, out=out)
        for d in ("typed", "lowphysical", "trial"):
            if d in inspect.signature(fn).parameters:
                args[d] = temp/d
                dep = "S"+s+{"typed":"Typed","lowphysical":"LowPhysical","trial":"Trial"}[d]
                deps[dep] = sha(args[d]/(dep+".lean"))
        fn(**{k: args.get(k, out) for k in inspect.signature(fn).parameters})
    return dict(meta, module=name, frequency=j, stage=stage, dependencies=deps,
                source_sha256=sha(out/(name+".lean")), input_sha256=plan["input_sha256"])
