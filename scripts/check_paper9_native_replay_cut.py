#!/usr/bin/env python3
"""Matched native exact-cut audit. All outputs remain independently replayed."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
from check_paper9_native_replay import fixture, controls
from check_paper9_factorized_receipt import compact

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary",type=Path)
    a=p.parse_args()
    accepted=refused=0
    with tempfile.TemporaryDirectory(prefix="p9-cut-audit-") as tmp:
        root=Path(tmp);rp=root/"receipt";tp=root/"trace"
        def run(ds,audit,session=False):
            args=[str(rp),str(tp),*map(str,ds)]
            if session:
                req=[str(rp),str(tp),str(len(ds)),*map(str,ds)]
                args=["--session","16777216",*req,*req]
            env=dict(os.environ,PAPER9_REPLAY_AUDIT_CUTS=audit,PAPER9_REPLAY_PROFILE="0")
            return subprocess.run([str(a.binary.resolve()),*args],env=env,capture_output=True,text=True,timeout=80)
        for d in (0,16,128,1024,10000):
            r,t,_,n,_=fixture(d);tp.write_bytes(t);ds=sorted({0,min(16,d),d})
            for body in (r,compact(r)):
                rp.write_text(body)
                cold=run(ds,"0");audited=run(ds,"1")
                assert cold.returncode==audited.returncode==0,(cold.stderr,audited.stderr)
                assert cold.stdout==audited.stdout
                assert audited.stderr.strip()==f"P9_CUT_AUDIT computed={n-1} reused=0"
                accepted+=1
                if d==10000:
                    replay=run(ds,"1",True);assert replay.returncode==0,replay.stderr
                    rows=[json.loads(line) for line in replay.stdout.splitlines()]
                    assert len(rows)==2 and all(row["result"]==json.loads(cold.stdout) for row in rows)
                    assert rows[1]["computed"]==0 and rows[1]["reused"]==n-1
                    assert replay.stderr.splitlines()==[f"P9_CUT_AUDIT computed={n-1} reused=0",f"P9_CUT_AUDIT computed=0 reused={n-1}"]
        r,t,_,n,_=fixture(128)
        for body,trace,ds in controls(r,t,n):
            rp.write_text(body);tp.write_bytes(trace);result=run(ds,"1")
            assert result.returncode!=0 and not result.stdout
            refused+=1
        print(f"P9_CUT_AUDIT_PASS accepted={accepted} refused={refused}",flush=True)
if __name__=="__main__": main()
