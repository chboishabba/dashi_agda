#!/usr/bin/env python3
"""GPU cross-process checkpoint and original immutable bundle acceptance.
Each producer invocation <=90s; resume revalidates untrusted arithmetic.
No physical execution claim in this source.
"""
import argparse
import subprocess
import tempfile
from pathlib import Path
from time import monotonic
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import paper9_gmp_proof_bundle as B

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("gpu",type=Path)
    p.add_argument("gmp",type=Path)
    p.add_argument("root",type=Path)
    p.add_argument("--mode",choices=sorted(B.GPU_FOREST_MODES),default="gpu_ntt_forest")
    p.add_argument("--native-replay",type=Path)
    a=p.parse_args()
    a.root.mkdir(parents=True,exist_ok=True)
    budget=64*1024*1024
    first=[7200,7500]
    depths=[7500,4000,7200,14000]
    start=monotonic()
    total=4+len(depths)+3
    done=0
    def progress():
        nonlocal done
        done+=1
        elapsed=max(monotonic()-start,1e-9)
        print(f"GPU_CHECKPOINT_PROGRESS completed={done} total={total} rate_per_min={60*done/elapsed:.2f} eta_s={elapsed*(total-done)/done:.2f}",flush=True)
    with tempfile.TemporaryDirectory(prefix=".gpu-checkpoint-",dir=a.root) as temp:
        work=Path(temp)
        root=a.root/"bundles"
        def gpu(ds,inp=None,out=None):
            return B.produce_session(a.gpu.resolve(),root,ds,a.mode,budget,90,
                                     checkpoint_in=inp,checkpoint_out=out,native_replay=a.native_replay)
        initial=gpu(first,out=work/"initial");progress()
        cp=Path(initial["checkpoints"][-1]["path"])
        resumed=gpu(depths,cp,work/"resumed");progress()
        fresh=gpu(depths);progress()
        cpu=B.produce_session(a.gmp.resolve(),root,depths,"stable_forest_peeled",budget,90,native_replay=a.native_replay);progress()
        restore=resumed["checkpoint_restore"][0]
        assert restore["authority"]=="exact_replay" and int(restore["entries"])>0
        repeat=resumed["occurrences"][0]["cache"]
        assert int(repeat["upper_joins"])==int(repeat["valuation_submissions"])==0
        assert int(repeat["reused_merges"])>0
        for x,y,z in zip(resumed["occurrences"],fresh["occurrences"],cpu["occurrences"]):
            assert x["manifest"]["files"]==y["manifest"]["files"]==z["manifest"]["files"]
            for row in (x,y,z): assert B.verify(root/row["bundle"],native_replay=a.native_replay)==row["manifest"]
            progress()
        data=cp.read_bytes()
        for tag,bad in (("truncated",data[:-1]),("trailing",data+b"x"),
                        ("poisoned",data[:-1]+(b"1" if data[-1:]!=b"1" else b"2"))):
            path=work/tag;path.write_bytes(bad);out=work/(tag+"-out")
            before=set(root.iterdir())
            try: gpu([7500],path,out)
            except (subprocess.CalledProcessError,ValueError):
                assert not out.exists() and set(root.iterdir())==before
                progress()
            else: raise AssertionError("accepted poisoned GPU checkpoint "+tag)
    print("GPU_CHECKPOINT_PASS",flush=True)

if __name__=="__main__":
    main()
