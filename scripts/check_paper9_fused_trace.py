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


def execute(binary, digits, receipt, trace, mode):
    start = monotonic()
    flags = {'post_admission':'--compact-trace',
             'fused':'--compact-trace-fused',
             'fused_reduced':'--compact-trace-fused-reduced',
             'fused_dag':'--compact-trace-fused-dag',
             'fused_adaptive':'--compact-trace-fused-adaptive'}
    # Independent process RSS, not cumulative RUSAGE_CHILDREN. GNU time
    # reports KiB on Linux. Time includes publication and process startup.
    rss_path = trace.with_suffix('.rss')
    proc = subprocess.run(['/usr/bin/time','-f','%M','-o',str(rss_path),
                           str(binary.resolve()), str(digits), str(receipt), str(trace),
                           flags[mode]], check=True, capture_output=True,
                          text=True, timeout=30)
    elapsed = monotonic()-start
    rss = int(rss_path.read_text().strip())
    assert rss > 0
    line, = [l for l in proc.stdout.splitlines() if l.startswith('TRACE_SUMMARY ')]
    row = dict(x.split('=', 1) for x in line.split()[1:])
    row = {k:int(v) if k!='mode' else v for k,v in row.items()}
    if mode in ('fused_dag','fused_adaptive'):
        dag, = [l for l in proc.stdout.splitlines() if l.startswith('DAG_SUMMARY ')]
        row.update({k:int(v) for k,v in (x.split('=',1) for x in dag.split()[1:])})
        assert row['computed_merges']+row['reused_merges']==row['scheduled_merges']
        assert row['peak_entries']<=8192
        if row['attempts']==1:
            assert row['hits']==row['reused_merges']==row['reopened_bytes']==0
        elif mode=='fused_dag' and digits==10000:
            assert row['hits']>0 and row['reused_merges']>0 and row['reopened_bytes']>0
    if mode=='fused_adaptive':
        repair, = [l for l in proc.stdout.splitlines() if l.startswith('REPAIR_SUMMARY ')]
        row.update({k:int(v) for k,v in (x.split('=',1) for x in repair.split()[1:])})
        assert row['root_repairs']+row['series_repairs']==row['attempts']-1
        assert row['trace_traversals']==row['source_traversals']==1+row['series_repairs']
        assert row['discarded_traces']==row['series_repairs']
        assert row['square_slack_repairs']<=row['root_repairs']
        if row['root_repairs']:
            assert row['root_reused_merges']>0
    return elapsed, rss, row


def matched(binary, digits, reps, folder, retry=False):
    modes = ('post_admission', 'fused', 'fused_reduced', 'fused_dag')
    paths = {m:(folder/(m+'.receipt'), folder/(m+'.trace')) for m in modes}
    timings = {m:[] for m in modes}
    counts = {m:[] for m in modes}
    rss = {m:[] for m in modes}
    for i in range(reps):
        for m in modes[i%len(modes):]+modes[:i%len(modes)]:
            elapsed, peak, row = execute(binary, digits, *paths[m], m)
            rss[m].append(peak)
            timings[m].append(elapsed)
            counts[m].append(row)
            assert row['mode']==m
            attempts = row['attempts']
            assert attempts>1 if retry else attempts==1
            assert row['source_traversals']==attempts+(m=='post_admission')
            assert row['trace_traversals']==(attempts if m!='post_admission' else 1)
            assert row['discarded_traces']==(attempts-1 if m!='post_admission' else 0)
        assert len({counts[m][-1]['attempts'] for m in modes})==1
        assert all(paths[modes[0]][j].read_bytes()==paths[m][j].read_bytes()
                   for m in modes[1:] for j in range(2))
    raw = paths['fused'][0].read_text()
    full_start = monotonic()
    doc = bridge.parse_native(raw)
    full_seconds = monotonic()-full_start
    replay = {}
    expressions = {}
    for m in modes:
        replay[m] = []
        for _ in range(reps):
            start = monotonic()
            assert bridge.parse_native(raw,paths[m][1])==doc
            replay[m].append(monotonic()-start)
        expressions[m] = owner.read_trace(paths[m][1],doc['n'])
    assert all(expressions[m]==expressions[modes[0]] for m in modes)
    row=dict(digits=digits,stress_retry=retry,sha=doc['sha256'],trace_bytes=paths['fused'][1].stat().st_size,
             timings_seconds=timings,median_seconds={m:statistics.median(timings[m]) for m in modes},
             peak_rss_kib=rss, median_rss_kib={m:statistics.median(rss[m]) for m in modes},
             independent_replay_seconds=replay, full_split_seconds=full_seconds, counts=counts)
    print(json.dumps(row),flush=True)
    return row


def adaptive_matched(binary, digits, reps, folder, retry=False):
    # Different repair schedules may produce different literal cutoffs.
    modes = ('fused_dag','fused_adaptive')
    rows = {m:[] for m in modes}
    for i in range(reps):
        docs = {}
        for m in modes[i%2:]+modes[:i%2]:
            rec,trace=folder/(m+'.adaptive.receipt'),folder/(m+'.adaptive.trace')
            elapsed,rss,counts=execute(binary,digits,rec,trace,m)
            raw=rec.read_text()
            start=monotonic()
            doc=bridge.parse_native(raw,trace)
            replay=monotonic()-start
            assert doc==bridge.parse_native(raw)
            docs[m]=doc
            rows[m].append(dict(seconds=elapsed,rss_kib=rss,replay_seconds=replay,
                                cutoff=doc['n'],sha=doc['sha256'],counts=counts))
        assert docs[modes[0]]['sha256']==docs[modes[1]]['sha256']
        if retry:
            assert rows['fused_adaptive'][-1]['counts']['root_repairs']>0
        else:
            assert all(rows[m][-1]['counts']['attempts']==1 for m in modes)
    print(json.dumps(dict(digits=digits,stress_retry=retry,adaptive_rows=rows)),flush=True)
    return rows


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
        adaptive=[adaptive_matched(a.binary,d,a.reps,folder) for d in a.digits]
        adaptive.append(adaptive_matched(a.retry_binary,10000,1,folder,retry=True))
        rec,trace=folder/'refused.receipt',folder/'refused.trace'
        # Existing destination files must not be touched by a failed stage.
        for p in (rec,trace): p.write_bytes(b'preexisting\n')
        for mode in ('--compact-trace-fused','--compact-trace-fused-reduced','--compact-trace-fused-dag','--compact-trace-fused-adaptive'):
            proc=subprocess.run([str(a.refusal_binary.resolve()),'10000',str(rec),str(trace),mode],
                                capture_output=True,text=True,timeout=15)
            assert proc.returncode!=0 and 'test attempt cap before admission' in proc.stderr
            assert all(p.read_bytes()==b'preexisting\n' for p in (rec,trace))
        print(json.dumps(dict(schema='paper9-fused-trace-v4',cases=rows,adaptive=adaptive,failed_stage_publication_refused=True,kernel_checked=False)),flush=True)


if __name__=='__main__': main()
