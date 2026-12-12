#!/usr/bin/env python3
"""Bounded publication/resume acceptance using the original bundle authority.
No production arithmetic in Python; no CI. Run under a 90s local wrapper.
"""
import argparse, subprocess, tempfile
from pathlib import Path
from time import monotonic
import paper9_gmp_proof_bundle as B

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary",type=Path)
    p.add_argument("--depth",type=int,default=10000)
    p.add_argument("--budget",type=int,default=64*1024*1024)
    a=p.parse_args()
    if not 100<=a.depth<=1000000 or a.budget<=0: p.error("bounded fixture")
    start=monotonic()
    checks=0
    with tempfile.TemporaryDirectory(prefix="paper9-checkpoint-control-") as td:
        work=Path(td); root=work/"bundles"
        def run(depths, inp=None, out=None):
            left=82-(monotonic()-start)
            if left<=0: raise TimeoutError("campaign budget exhausted")
            return B.produce_session(a.binary.resolve(),root,depths,"stable_forest_peeled",
                a.budget,timeout=left,checkpoint_in=inp,checkpoint_out=out)
        def report():
            nonlocal checks
            checks+=1;print(f"PASS checks={checks} elapsed={monotonic()-start:.3f}s",flush=True)
        first=run([a.depth],out=work/"checkpoints")
        assert len(first["checkpoints"])==1
        cp=Path(first["checkpoints"][0]["path"]); B.regular(cp)
        depths=[a.depth,a.depth+17,a.depth//2,2*a.depth]
        resumed=run(depths,cp,work/"resumed")
        fresh=run(depths)
        assert len(resumed["checkpoint_restore"])==1
        assert int(resumed["occurrences"][0]["cache"]["reused_merges"])>0
        for l,r in zip(resumed["occurrences"],fresh["occurrences"]):
            assert l["manifest"]==r["manifest"] and l["bundle"]==r["bundle"]
            assert B.verify(root/l["bundle"])==l["manifest"]; report()
        for name,data in (("truncated",cp.read_bytes()[:-1]),("trailing",cp.read_bytes()+b"x"),
                          ("wrong_schema",cp.read_bytes()[:4]+b"X"+cp.read_bytes()[5:])):
            bad=work/name;bad.write_bytes(data);out=work/(name+"-out")
            before=set(root.iterdir())
            try: run([a.depth],bad,out)
            except (subprocess.CalledProcessError,ValueError):
                assert not out.exists() and set(root.iterdir())==before;report()
            else: raise AssertionError("accepted poisoned checkpoint "+name)
    print(f"COMPLETE checks={checks}; independent replay; no kernel claim",flush=True)
if __name__=="__main__": main()
