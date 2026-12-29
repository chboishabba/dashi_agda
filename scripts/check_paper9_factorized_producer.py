#!/usr/bin/env python3
"""Compare actual native producer admission, including adaptive repair decisions."""
import argparse
import json
import os
import pathlib
import subprocess
import tempfile
import time
import paper9_gmp_proof_bundle as B
import paper9_native_receipt_to_agda as A

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("producer",type=pathlib.Path);p.add_argument("verifier",type=pathlib.Path)
    p.add_argument("--digits",nargs="+",type=int,default=[0,16,128,1024,10000])
    p.add_argument("--require-repair",action="store_true")
    a=p.parse_args();producer=a.producer.resolve();verifier=a.verifier.resolve()
    modes=("reduced","adaptive","valuation4_dag_peeled","stable_forest_peeled")
    total=len(modes)*len(a.digits);done=repairs=0;start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="p9-producer-endpoint-") as td:
        root=pathlib.Path(td)
        for d in a.digits:
            for mode in modes:
                observed=[]
                for label,fmt,endpoint in (("legacy","expanded","legacy"),("compact-legacy","factorized","legacy"),("compact","factorized","factorized"),("compact-audit","factorized","audit")):
                    stage=root/f"{d}-{mode}-{label}";stage.mkdir()
                    env=dict(os.environ,PAPER9_RECEIPT_FORMAT=fmt,PAPER9_PRODUCER_ENDPOINT_MODE=endpoint,
                             PAPER9_REPLAY_ENDPOINT_MODE="shared",PAPER9_REPLAY_AUDIT_COARSENING="0")
                    out=subprocess.run([str(producer),str(d),str(stage/"receipt"),str(stage/"trace"),B.ALL_MODES[mode]],env=env,capture_output=True,text=True,timeout=80,check=True)
                    doc,rows=B.replay_members(stage,sorted({0,min(16,d),d}),verifier)
                    cert=B.parse_records(out.stdout,"CERT")
                    trace=B.parse_records(out.stdout,"TRACE_SUMMARY")
                    repair=B.parse_records(out.stdout,"REPAIR_SUMMARY")
                    peeled=B.parse_records(out.stdout,"PEELED_SUMMARY")
                    assert len(cert)==len(trace)==1 and doc["digits"]==d
                    if label=="legacy":expanded=(stage/"receipt").read_text()
                    else:assert A.expand_factorized((stage/"receipt").read_text(),stage/"trace")==expanded
                    observed.append((doc,rows,cert,trace,repair,peeled,(stage/"trace").read_bytes()))
                assert all(o==observed[0] for o in observed[1:])
                repairs+=int(observed[0][3][0]["attempts"])-1
                done+=1;elapsed=max(time.monotonic()-start,1e-9)
                print(f"FACTORIZED_PRODUCER_PROGRESS completed={done} total={total} rate_per_min={60*done/elapsed:.2f} eta_s={elapsed*(total-done)/done:.2f}",flush=True)
        if a.require_repair:assert repairs>0
        print("FACTORIZED_PRODUCER_INTEGRATION_PASS",json.dumps(dict(cases=done,arms=4,retries=repairs)),flush=True)
if __name__=="__main__":main()
