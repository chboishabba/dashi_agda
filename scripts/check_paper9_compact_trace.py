#!/usr/bin/env python3
"""Actual GMP compact/text/full replay comparison; no kernel claim."""
import argparse
import json
import statistics
import subprocess
import tempfile
from pathlib import Path
from time import monotonic

import check_paper9_gmp_certificate_receipt as original
import paper9_gmp_trace_to_lean as owner
import paper9_native_receipt_to_agda as bridge


def refused(action):
    try:
        action()
    except ValueError:
        return 1
    raise AssertionError("invalid compact trace admitted")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("binary",type=Path)
    ap.add_argument("--digits",type=int,nargs="+",default=[16,1000,10000,100000])
    ap.add_argument("--reps",type=int,default=3)
    args=ap.parse_args()
    assert args.reps>0 and args.reps%2==1
    cases=[]
    controls=0
    with tempfile.TemporaryDirectory(prefix="paper9-compact-") as folder:
        root=Path(folder)
        for d in args.digits:
            receipts={m:root/(m+".receipt") for m in ("full","text","compact")}
            traces={m:root/(m+".trace") for m in ("text","compact")}
            modes=list(receipts)
            emit={m:[] for m in modes}
            replay={m:[] for m in modes}
            for i in range(args.reps):
                for m in modes[i%3:]+modes[:i%3]:
                    argv=[str(args.binary.resolve()),str(d),str(receipts[m])]
                    if m!="full": argv.append(str(traces[m]))
                    if m=="compact": argv.append("--compact-trace")
                    start=monotonic()
                    subprocess.run(argv,check=True,timeout=20,capture_output=True)
                    emit[m].append(monotonic()-start)
                assert len({f.read_bytes() for f in receipts.values()})==1
                text=receipts["full"].read_text()
                docs={}
                for m in modes[i%3:]+modes[:i%3]:
                    start=monotonic()
                    docs[m]=bridge.parse_native(text,traces.get(m))
                    replay[m].append(monotonic()-start)
                assert docs["full"]==docs["text"]==docs["compact"]
            doc=docs["full"]
            n=doc["n"]
            assert owner.read_trace(traces["text"],n)==owner.read_trace(traces["compact"],n)
            depths=list(range(17)) if d==16 else [0,d//2,d]
            rows=bridge.prefixes(doc,depths)
            for m in ("text","compact"):
                assert bridge.prefixes(docs[m],depths)==rows
                for emit_proof in (bridge.agda_batch,bridge.agda_literal_batch):
                    assert emit_proof(doc,rows,"Paper9Compact") == emit_proof(docs[m],rows,"Paper9Compact")
            old=original.split
            def forbidden(*args): raise AssertionError("compact replay called full split")
            original.split=forbidden
            try: assert bridge.parse_native(text,traces["compact"])==doc
            finally: original.split=old
            if d==16:
                good=traces["compact"].read_bytes()
                bad=root/"bad.trace"
                # All proper truncations, trailing bytes, invalid cutoff,
                # oversized factor, noncanonical magnitude, nondivisor.
                mutations=[good[:i] for i in range(len(good))]
                mutations += [good+b"\0",good[:7]+(n+1).to_bytes(4,"big")+good[11:],
                              good[:11]+b"\xff\xff\xff\xff"+good[15:],
                              good[:15]+b"\x00"+good[16:],good[:15]+b"\x01"+good[16:],
                              good[:15]+b"\x7f"+good[16:],good[:15]+b"\x3c"+good[16:]]
                for data in mutations:
                    bad.write_bytes(data)
                    controls+=refused(lambda:bridge.parse_native(text,bad))
            case=dict(digits=d,terms=n,depths=len(rows),sha=doc["sha256"],
                      trace_bytes={m:p.stat().st_size for m,p in traces.items()},
                      emission_seconds=emit,replay_seconds=replay,
                      median_emission_seconds={m:statistics.median(v) for m,v in emit.items()},
                      median_replay_seconds={m:statistics.median(v) for m,v in replay.items()})
            cases.append(case)
            print(json.dumps(case),flush=True)
    print(json.dumps(dict(schema="paper9-compact-trace-v1",cases=cases,
                          negative_controls=controls,kernel_checked=False)),flush=True)


if __name__=="__main__": main()
