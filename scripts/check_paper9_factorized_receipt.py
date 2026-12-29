#!/usr/bin/env python3
"""Matched expanded/factorized certificates with exact source trace and output parity."""
import argparse
import hashlib
import json
import os
import pathlib
import statistics
import subprocess
import tempfile
import time
from check_paper9_native_replay import fixture

SCHEMA='paper9-gmp-factorized-coordinate-v1'

def compact(expanded):
    # Test fixture only, not the production writer.
    fields=dict((v[0],v[1:]) for v in (line.split() for line in expanded.splitlines()))
    rows=[('schema',SCHEMA),('formal_status',*fields['formal_status']),('digits',*fields['digits']),
          ('cutoff',*fields['cutoff']),('root_bits',*fields['root_bits']),('sqrt',fields['sqrt'][0]),
          ('floor',*fields['floor']),('sha',*fields['sha'])]
    return ''.join(' '.join(row)+'\n' for row in rows)

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('binary',type=pathlib.Path)
    p.add_argument('--fixtures',type=pathlib.Path);p.add_argument('--reference',action='store_true')
    p.add_argument('--digits',type=int,nargs='+',default=[0,1,16,128,1024,10000,50000,100000])
    p.add_argument('--reps',type=int,choices=(1,3,5),default=3);a=p.parse_args();binary=a.binary.resolve()
    if a.reference: import paper9_native_receipt_to_agda as ref
    with tempfile.TemporaryDirectory(prefix='p9-factorized-') as td:
        root=pathlib.Path(td);rp=root/'receipt';tp=root/'trace';accepted=0;refusals=0
        def run(ds,mode='shared',audit='0'):
            env=dict(os.environ,PAPER9_REPLAY_ENDPOINT_MODE=mode,PAPER9_REPLAY_AUDIT_COARSENING=audit,PAPER9_REPLAY_PROFILE='0')
            start=time.monotonic();proc=subprocess.run([str(binary),str(rp),str(tp),*map(str,ds)],capture_output=True,text=True,env=env,timeout=80)
            return proc,time.monotonic()-start
        def check(r,t,d,x,n,bits):
            nonlocal accepted
            f=compact(r);tp.write_bytes(t);ds=sorted({0,min(16,d),d//2,d})
            want=dict(digits=d,n=n,bits=bits,sha256=hashlib.sha256(x.encode()).hexdigest(),prefixes=[dict(depth=j,floor=x[:j+1],sha256=hashlib.sha256(x[:j+1].encode()).hexdigest()) for j in ds])
            arms=[('expanded',r,'shared','0'),('factorized',f,'shared','0'),('factorized-direct',f,'direct','0'),('factorized-audit',f,'shared','1')]
            times={v[0]:[] for v in arms}
            for i in range(a.reps):
                for label,body,mode,audit in arms[i%4:]+arms[:i%4]:
                    rp.write_text(body);proc,elapsed=run(ds,mode,audit)
                    if proc.returncode:raise ValueError(proc.stderr)
                    assert json.loads(proc.stdout)==want
                    times[label].append(elapsed);accepted+=1
            if a.reference:
                assert ref.expand_factorized(f,tp)==r
                doc=ref.parse_native(f,tp);old=ref.parse_native(r,tp)
                assert doc==old and ref.prefixes(doc,ds)==want['prefixes']
            print('P9_FACTORIZED_METRICS',json.dumps(dict(digits=d,expanded_bytes=len(r.encode()),factorized_bytes=len(f.encode()),trace_bytes=len(t),**{label:statistics.median(v) for label,v in times.items()})),flush=True)
        for d in a.digits:
            r,t,x,n,bits=fixture(d);check(r,t,d,x,n,bits)
        if a.fixtures:
            for path in sorted(a.fixtures.glob('*.receipt')):
                r=path.read_text();v=dict((row[0],row[1:]) for row in (l.split() for l in r.splitlines()));check(r,path.with_suffix('.trace').read_bytes(),int(v['digits'][0]),v['floor'][0],int(v['cutoff'][0]),int(v['root_bits'][0]))
        r,t,x,n,bits=fixture(128);f=compact(r);ds=[0,16,128]
        def mutate(key,value):return ''.join((key+' '+value+'\n') if l.split()[0]==key else l+'\n' for l in f.splitlines())
        bad=[(f,t[:-1]),(f,t+b'x'),(f,b'X'+t[1:]),(f,t[:7]+(n+1).to_bytes(4,'big')+t[11:]),(f,t[:11]+b'\xff'*4+t[15:]),
             (f+'floor 3\n',t),(f+'prefix 1 1 1\n',t),(mutate('schema','paper9-gmp-native-coordinate-v1'),t),
             (mutate('formal_status','accepted'),t),(mutate('digits','0128'),t),(mutate('cutoff',str(n+1)),t),
             (mutate('root_bits',str(bits+1)),t),(mutate('sqrt',str(int(next(l.split()[1] for l in f.splitlines() if l.startswith('sqrt ')))+1)),t),
             (mutate('floor',str(int(x)+1)),t),(mutate('sha','0'*64),t),(mutate('sqrt','1 2'),t),
             (''.join(l+'\n' for l in f.splitlines() if not l.startswith('sqrt ')),t)]
        bad.extend((mutate(key,'-0'),t) for key in ('digits','cutoff','root_bits','sqrt','floor'))
        for body,trace in bad:
            rp.write_text(body);tp.write_bytes(trace)
            for mode,audit in [('shared','0'),('direct','0'),('shared','1')]:
                proc,_=run(ds,mode,audit);assert proc.returncode and not proc.stdout;refusals+=1
        print(f'P9_FACTORIZED_PASS accepted={accepted} refusals={refusals}',flush=True)
if __name__=='__main__':main()
