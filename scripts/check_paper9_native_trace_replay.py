#!/usr/bin/env python3
"""Exact original source trace / full split BIDI, independent of any kernel.

The committed 16-digit GMP receipt is the authority for the small fixture.
Generate its trace using literal source leaves and exact projective merges,
then compare both independent replay routes. An optional actual GMP binary
can emit native receipts/traces for additional matched precision tests.
"""
import argparse
import hashlib
import json
import math
import subprocess
import tempfile
from pathlib import Path
from time import monotonic

import check_paper9_gmp_certificate_receipt as original
import paper9_gmp_trace_to_lean as trace_owner
import paper9_native_receipt_to_agda as bridge

ROOT = Path(__file__).resolve().parents[1]


def reference_trace(n):
    rows = [f"paper9-postorder-v1 {n}"]
    def walk(a, b):
        if b-a == 1:
            v = original.atom(a)
            rows.append("leaf " + " ".join(map(str, (a, *v))))
            return v
        m = (a+b)//2
        l, r = walk(a,m), walk(m,b)
        g = math.gcd(l[0],r[1])
        lp, rq = l[0]//g, r[1]//g
        v = (lp*r[0], l[1]*rq, l[2]*rq+lp*r[2])
        rows.append("join " + " ".join(map(str, (a,m,b,g,lp,rq,*v))))
        return v
    p,q,t = walk(0,n)
    leaf = original.atom(n)
    rows.append("leaf " + " ".join(map(str,(n,*leaf))))
    rows.append("append " + " ".join(map(str,(n,p*leaf[0],q*leaf[1],t*leaf[1]+p*leaf[2]))))
    return "\n".join(rows)+"\n"


def refused(f):
    try:
        f()
    except (ValueError, KeyError):
        return 1
    raise AssertionError("tampered input admitted")


def check(text, trace, depths):
    start=monotonic()
    a = bridge.parse_native(text)
    full=monotonic()-start
    start=monotonic()
    b = bridge.parse_native(text, trace)
    post=monotonic()-start
    assert a == b
    rows = bridge.prefixes(a,depths)
    assert rows == bridge.prefixes(b,depths)
    for emitter in (bridge.agda_batch, bridge.agda_literal_batch):
        assert emitter(a,rows,"Paper9TraceReplay") == emitter(b,rows,"Paper9TraceReplay")
    # Confirm that trace authentication and rendering do not call full split.
    old=original.split
    def forbidden(*args):
        raise AssertionError("unexpected full split in trace lane")
    original.split=forbidden
    try:
        assert bridge.parse_native(text,trace)==a
        assert bridge.agda_literal_batch(b,rows,"Paper9TraceReplay").count("deep : Literal.Cross")==1
    finally:
        original.split=old
    n=a["n"]
    p,q,t=trace_owner.read_trace(trace,n,emit=False)
    P,Q,T=trace_owner.read_trace(trace,n,emit=True)
    assert (p,q)==(P,Q) and t is None and T
    return dict(digits=a["digits"],terms=n,depths=len(rows),full_seconds=full,trace_seconds=post,
                trace_bytes=trace.stat().st_size,source_agreement=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary",type=Path)
    ap.add_argument("--digits",type=int,nargs="+",default=[100,1000,10000])
    args=ap.parse_args()
    fixture=(ROOT/"Docs/support/reference/Paper9NativeBatch16.receipt").read_text()
    with tempfile.TemporaryDirectory() as folder:
        file=Path(folder)/"trace"
        file.write_text(reference_trace(3))
        result=[check(fixture,file,list(range(17)))]
        good=file.read_text()
        controls=0
        for i,line in enumerate(good.splitlines()[1:],1):
            # Change each coordinate individually, preserving row arity.
            cols=line.split()
            for j in range(1,len(cols)):
                lines=good.splitlines()
                mutated=cols.copy()
                mutated[j]=str(int(mutated[j])+1)
                lines[i]=" ".join(mutated)
                file.write_text("\n".join(lines)+"\n")
                # Some alternative valid reduction witnesses may describe an
                # equivalent tree; a single changed coordinate cannot.
                controls+=refused(lambda:bridge.parse_native(fixture,file))
        for malformed in ("",good+"leaf 0 1 1 13591409\n",good.replace("paper9-postorder-v1 3","paper9-postorder-v1 4"),"paper9-postorder-v1 3\njoin 0 1 2 1 1 1 1 1 1\n"):
            file.write_text(malformed)
            controls+=refused(lambda:bridge.parse_native(fixture,file))
        if args.binary:
            receipt=Path(folder)/"receipt"
            for d in args.digits:
                subprocess.run([str(args.binary.resolve()),str(d),str(receipt),str(file)],check=True,timeout=30,capture_output=True)
                result.append(check(receipt.read_text(),file,[0,d//2,d]))
    print(json.dumps(dict(schema="paper9-trace-replay-bidi-v1",cases=result,negative_controls=controls,
                          native_binary_used=bool(args.binary),kernel_checked=False)))

if __name__=="__main__":
    main()
