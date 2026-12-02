#!/usr/bin/env python3
"""Shared independent replay, deepest projection and immutable preparation."""
import argparse
import hashlib
import os
import pathlib
import subprocess
import tempfile
from check_paper9_native_replay import fixture
import paper9_gmp_proof_bundle as B

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("verifier",type=pathlib.Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="p9-shared-publication-") as td:
        root=pathlib.Path(td)
        items=[]
        for i,d in enumerate([10000,10240,10240,5000,20000]):
            stage=root/f"private-{i}";stage.mkdir()
            r,t,x,n,bits=fixture(d)
            (stage/"receipt").write_text(r);(stage/"trace").write_bytes(t)
            cert=dict(digits=str(d),cutoff=str(n),bits=str(bits),sha=hashlib.sha256(x.encode()).hexdigest())
            items.append((stage,sorted({0,16,d//2,d}),"reduced",cert))
        os.environ["PAPER9_REPLAY_AUDIT_COARSENING"]="1"
        baseline,_=B.prepare_many(items,a.verifier,0)
        os.environ["PAPER9_REPLAY_AUDIT_COARSENING"]="0"
        warm,account=B.prepare_many(items,a.verifier,16*1024*1024)
        assert [x["manifest"] for x in warm]==[x["manifest"] for x in baseline]
        assert warm[2]["replay_cache"]["computed"]==0 and warm[2]["replay_cache"]["reused"]>0
        trace=items[-1][0]/"trace";good=trace.read_bytes()
        trace.write_bytes(good[:-1])
        try: B.prepare_many(items,a.verifier,16*1024*1024)
        except (subprocess.CalledProcessError,ValueError): pass
        else: raise AssertionError("late poisoned trace admitted")
        trace.write_bytes(good)
        checked,_=B.prepare_many(items,a.verifier,16*1024*1024)
        bundles=root/"bundles";bundles.mkdir()
        for item,r in zip(items,checked):
            result=B.publish_prepared(item[0],bundles,r)
            assert B.verify(bundles/result["bundle"],native_replay=a.verifier)==result["manifest"]
        print("SHARED_PUBLISHER_PASS occurrences=",len(items),"account=",account,flush=True)
if __name__=="__main__":
    main()
