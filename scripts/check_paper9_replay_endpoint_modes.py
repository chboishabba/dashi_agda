#!/usr/bin/env python3
"""Matched independent native endpoint modes; all use identical receipt bytes."""
import argparse
import hashlib
import json
import math
import os
import pathlib
import statistics
import subprocess
import tempfile
import time
from check_paper9_native_replay import fixture, controls

PHASES=('parse_s','trace_s','coordinate_s','sqrt_s','corner_s','residual_s','prefix_s')
MODES=(('direct','0'),('shared','0'),('shared','1'))

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('binary',type=pathlib.Path)
    p.add_argument('--reps',type=int,choices=(1,3,5),default=3)
    p.add_argument('--digits',type=int,nargs='+',default=[0,1,16,32,128,512,1024,3000,10000,50000,100000])
    a=p.parse_args();binary=a.binary.resolve();count=0
    with tempfile.TemporaryDirectory(prefix='p9-endpoint-') as tmp:
        root=pathlib.Path(tmp);rp=root/'receipt';tp=root/'trace'
        def run(ds,mode,audit,session=False):
            argv=[str(binary),str(rp),str(tp),*map(str,ds)]
            if session: argv=[str(binary),'--session','16777216',*([str(rp),str(tp),str(len(ds)),*map(str,ds)]*2)]
            env=dict(os.environ,PAPER9_REPLAY_ENDPOINT_MODE=mode,PAPER9_REPLAY_AUDIT_COARSENING=audit,PAPER9_REPLAY_PROFILE='1')
            start=time.monotonic();proc=subprocess.run(argv,env=env,capture_output=True,text=True,timeout=80)
            return proc,time.monotonic()-start
        for d in a.digits:
            r,t,x,n,bits=fixture(d);rp.write_text(r);tp.write_bytes(t);ds=sorted({0,min(16,d),d//2,d})
            want=dict(digits=d,n=n,bits=bits,sha256=hashlib.sha256(x.encode()).hexdigest(),prefixes=[dict(depth=j,floor=x[:j+1],sha256=hashlib.sha256(x[:j+1].encode()).hexdigest()) for j in ds])
            samples={m:[] for m in MODES}
            for i in range(a.reps):
                for mode,audit in MODES[i%3:]+MODES[:i%3]:
                    proc,wall=run(ds,mode,audit)
                    if proc.returncode: raise ValueError(proc.stderr)
                    if json.loads(proc.stdout)!=want: raise ValueError('endpoint parity')
                    lines=proc.stderr.splitlines();assert len(lines)==1 and lines[0].startswith('P9_REPLAY_PHASE ')
                    row=dict(v.split('=',1) for v in lines[0].split()[1:]);assert row['digits']==str(d) and row['endpoint']==mode and row['audit']==audit
                    v={k:float(row[k]) for k in PHASES};assert all(math.isfinite(x) and x>=0 for x in v.values());v['wall_s']=wall
                    samples[(mode,audit)].append(v);count+=1
            for m,vs in samples.items():
                print('REPLAY_ENDPOINT_METRICS',json.dumps(dict(digits=d,mode=m[0],audit=m[1],reps=a.reps,**{k:statistics.median(v[k] for v in vs) for k in (*PHASES,'wall_s')}),sort_keys=True),flush=True)
            if d>=10000:
                for mode,audit in MODES:
                    proc,_=run(ds,mode,audit,True);assert proc.returncode==0,proc.stderr
                    rows=[json.loads(l) for l in proc.stdout.splitlines()];assert len(rows)==2 and all(v['result']==want for v in rows)
                    assert rows[1]['computed']==0 and rows[1]['reused']==n-1
        r,t,_,n,_=fixture(128);bad=controls(r,t,n);refused=0
        for rr,tt,ds in bad:
            rp.write_text(rr);tp.write_bytes(tt)
            for mode,audit in MODES:
                proc,_=run(ds,mode,audit)
                assert proc.returncode!=0 and not proc.stdout
                refused+=1
        print(f'REPLAY_ENDPOINT_PASS accepted={count} refusals={refused}',flush=True)
if __name__=='__main__':main()
