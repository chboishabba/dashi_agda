#!/usr/bin/env python3
"""Matched original compact trace emission; local GMP, no kernel claim."""
import argparse
import json
import statistics
import subprocess
import tempfile
from pathlib import Path
from time import monotonic

import paper9_native_receipt_to_agda as bridge
import paper9_gmp_trace_to_lean as owner


def execute(binary, digits, receipt, trace, fused):
    start = monotonic()
    proc = subprocess.run([str(binary.resolve()), str(digits), str(receipt), str(trace),
                           '--compact-trace-fused' if fused else '--compact-trace'],
                          check=True, capture_output=True, text=True, timeout=30)
    elapsed = monotonic()-start
    line, = [l for l in proc.stdout.splitlines() if l.startswith('TRACE_SUMMARY ')]
    row = dict(x.split('=', 1) for x in line.split()[1:])
    return elapsed, {k:int(v) if k!='mode' else v for k,v in row.items()}


def matched(binary, digits, reps, folder, retry=False):
    modes = ('post_admission', 'fused')
    paths = {m:(folder/(m+'.receipt'), folder/(m+'.trace')) for m in modes}
    timings = {m:[] for m in modes}
    counts = {m:[] for m in modes}
    for i in range(reps):
        for m in modes[i%2:]+modes[:i%2]:
            elapsed, row = execute(binary, digits, *paths[m], m=='fused')
            timings[m].append(elapsed)
            counts[m].append(row)
            assert row['mode']==m
            attempts = row['attempts']
            assert attempts>1 if retry else attempts==1
            assert row['source_traversals']==attempts+(m=='post_admission')
            assert row['trace_traversals']==(attempts if m=='fused' else 1)
            assert row['discarded_traces']==(attempts-1 if m=='fused' else 0)
        assert counts[modes[0]][-1]['attempts']==counts[modes[1]][-1]['attempts']
        assert all(paths[modes[0]][j].read_bytes()==paths[modes[1]][j].read_bytes() for j in range(2))
    raw = paths['fused'][0].read_text()
    doc = bridge.parse_native(raw,paths['fused'][1])
    assert doc==bridge.parse_native(raw)
    assert owner.read_trace(paths['fused'][1],doc['n'])==owner.read_trace(paths['post_admission'][1],doc['n'])
    row=dict(digits=digits,stress_retry=retry,sha=doc['sha256'],trace_bytes=paths['fused'][1].stat().st_size,
             timings_seconds=timings,median_seconds={m:statistics.median(timings[m]) for m in modes},counts=counts)
    print(json.dumps(row),flush=True)
    return row


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('binary',type=Path)
    ap.add_argument('--retry-binary',type=Path,required=True)
    ap.add_argument('--refusal-binary',type=Path,required=True)
    ap.add_argument('--digits',nargs='+',type=int,default=[1000,10000,100000])
    ap.add_argument('--reps',type=int,default=3)
    a=ap.parse_args()
    assert a.reps>0 and a.reps%2==1
    with tempfile.TemporaryDirectory(prefix='paper9-fused-') as path:
        folder=Path(path)
        rows=[matched(a.binary,d,a.reps,folder) for d in a.digits]
        rows.append(matched(a.retry_binary,10000,1,folder,retry=True))
        rec,trace=folder/'refused.receipt',folder/'refused.trace'
        # Existing destination files must not be touched by a failed stage.
        for p in (rec,trace): p.write_bytes(b'preexisting\n')
        proc=subprocess.run([str(a.refusal_binary.resolve()),'10000',str(rec),str(trace),'--compact-trace-fused'],
                            capture_output=True,text=True,timeout=15)
        assert proc.returncode!=0 and 'test attempt cap before admission' in proc.stderr
        assert all(p.read_bytes()==b'preexisting\n' for p in (rec,trace))
        print(json.dumps(dict(schema='paper9-fused-trace-v1',cases=rows,failed_stage_publication_refused=True,kernel_checked=False)),flush=True)


if __name__=='__main__': main()
