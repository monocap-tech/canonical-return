"""Synthetic external replay tests. These do not certify native execution."""
import hashlib
import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from tail_bulk_native_audit import reconstruct, sha, END, frozen_plan
from test_tail_bulk import fixture


class Replay(unittest.TestCase):
    def test_external(self):
        root = Path(__file__).resolve().parents[3]/"custody/cr-alp-driver"
        pin = "3e6e8f2d81854574e51e0181e518c1791a1001ce9f979bb93456c97f74cf10cc"
        plan = frozen_plan(1, root)
        chunk = fixture(plan, plan["batches"][1])
        key = chunk["id"]
        with TemporaryDirectory() as temp:
            req = Path(temp)/"request.json"
            req.write_text(json.dumps(dict(checkpoint_sha256=pin, workers=1,
                                           batches=[key], CR_ALP_admitted=False)))
            candidate = dict(run_id=1, head_sha="a"*40, request_sha256=sha(req),
                             checkpoint_sha256=pin, chunks=[chunk], CR_ALP_admitted=False)
            data = (json.dumps(candidate, sort_keys=True, separators=(",", ":"))+"\n").encode()
            rows = chunk["rows"]
            lines = ["PASS_DR006A22_FIFTEEN_MODE_COVERAGE_NO_ADMISSION"]
            for row in rows:
                lines.append(row["module"])
                lines.extend("'"+n+"' does not depend on any axioms" for n in row["names"])
                lines.append("WALL=1.00 RSS_KB=500")
            lines.extend("BULK_ROW "+key+" "+json.dumps(row, sort_keys=True) for row in rows)
            lines.extend([chunk["marker"], "BULK_CANDIDATE_SHA256 "+hashlib.sha256(data).hexdigest(),
                          END, "WAVE_WALL=129.00 MAX_RSS_KB=500"])
            log = "\n".join("2026-12-15T23:59:59.000Z "+x for x in lines)
            def replay(raw):
                return reconstruct(root, req, raw, 1, "a"*40)
            self.assertEqual(replay(log)[0], data)
            interleaved = lines[:-1]
            interleaved.insert(-4, lines[-1])
            self.assertEqual(replay("\n".join(interleaved))[0], data)
            for bad in [interleaved + [lines[-1]], [lines[-1]] + lines[:-1],
                        lines[:-1] + ["##[group]Upload", lines[-1]]]:
                with self.assertRaises((AssertionError, ValueError)):
                    replay("\n".join(bad))
            for old, new in [(lines[2], ""), (lines[2], lines[2]+"\n"+lines[2]),
                             (chunk["marker"], "missing"), (END, END+"\n"+END),
                             ("BULK_CANDIDATE_SHA256 ", "BULK_CANDIDATE_SHA256 0"),
                             ("WALL=1.00", "missing"), ("WAVE_WALL=", "missing"),
                             ("does not depend on any axioms", "depends on axioms: [sorryAx]")]:
                with self.assertRaises((AssertionError, ValueError)):
                    replay(log.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
