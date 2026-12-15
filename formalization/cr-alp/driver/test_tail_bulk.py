"""Synthetic receipt tests only. No Lean or coverage claim."""
import hashlib
import unittest
from pathlib import Path
from tail_bulk_run import declarations
from tail_bulk_verify import (DIGEST, EDGES, OFF_EDGES, LOW, TRIAL, TYPED,
                              frozen_plan, inventory, pending, program, verify_chunk)


def fixture(plan,batch):
    s=plan["sector"]
    by_key={}
    values={"S"+s+k:v[s] for k,v in (("Typed",TYPED),("LowPhysical",LOW),("Trial",TRIAL))}
    rows=[]
    for stage,j,module,names in inventory(batch):
        edges=EDGES[stage] if batch["kind"]=="overlap" else OFF_EDGES.get(stage,EDGES[stage])
        deps=["S"+s+d if d[0].isupper() else by_key[d,None if d=="weight" else j] for d in edges]
        by_key[stage,j]=module
        values[module]=hashlib.sha256(("fixture"+module).encode()).hexdigest()
        rows.append(dict(program(batch,stage,j)[1],stage=stage,frequency=j,module=module,
                         dependencies={d:values[d] for d in deps},source_sha256=values[module],
                         input_sha256=plan["input_sha256"],names=names,axioms={n:[] for n in names}))
    return dict(id=batch["id"],modes=batch["modes"],plan_sha256=DIGEST[int(s)],rows=rows,
                marker="PASS_DR006A22_"+batch["id"]+"_NO_ADMISSION")


class Gates(unittest.TestCase):
    def test_inventory(self):
        root=Path(__file__).resolve().parent
        root=next((p/"custody/cr-alp-driver" for p in root.parents
                   if (p/"custody/cr-alp-driver").is_dir()),root)
        for sector in (1,2):
            plan=frozen_plan(sector,root)
            done=list(plan["pilot_modes"].values())+plan["batches"][0]["modes"]
            todo=pending(plan,done)
            with self.assertRaises(ValueError):
                pending(plan,done+todo[0]["modes"][:1])
            with self.assertRaises(ValueError):
                pending(plan,done+done[:1])
            for b in todo:
                if b in (todo[0],todo[-1]):
                    chunk=fixture(plan,b)
                    verify_chunk(plan,chunk)
                    row=chunk["rows"][-1]
                    for k,v in (("dependencies",{}),("names",[]),("generator_blob","bad"),
                                ("axioms",{n:["sorryAx"] for n in row["names"]})):
                        old=row[k]
                        row[k]=v
                        with self.assertRaises(AssertionError):
                            verify_chunk(plan,chunk)
                        row[k]=old
                    chunk["rows"].pop()
                    with self.assertRaises(ValueError):
                        verify_chunk(plan,chunk)
                done.extend(b["modes"])
            self.assertEqual(pending(plan,done),[])
            self.assertEqual(set(done),set(range(88-sector,2049,2)))

    def test_log(self):
        body="#print axioms Test"
        log="'Test' depends on axioms: [propext, Classical.choice]\n"
        self.assertEqual(len(declarations(body,log,["Test"])),1)
        for bad in ("",log+log,log+"error: bad",log.replace("propext","sorryAx")):
            with self.assertRaises(AssertionError):
                declarations(body,bad,["Test"])


if __name__=="__main__":
    unittest.main()
