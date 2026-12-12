#!/usr/bin/env python3
"""Cold/warm independent replay; byte mismatches never authorize cache hits."""
import argparse
import hashlib
import json
import math
import pathlib
import subprocess
import tempfile
import time
from check_paper9_native_replay import fixture, leaf, join

def alternate(d):
    # All-unit factors are legal, non-maximal cancellation witnesses.
    # Same literal source ratio, different signed root coordinates/bytes.
    n=d//14+2; bits=math.ceil(d*math.log2(10))+64
    def walk(a,b):
        if b-a==1:return leaf(a)
        m=(a+b)//2;return join(walk(a,m),walk(m,b))
    a=walk(0,n);b=join(a,leaf(n));s=1<<bits;r=math.isqrt(10005*s*s)
    lo,hi=(a,b) if a[2]*b[1]<=b[2]*a[1] else (b,a)
    ln,ld,un,ud=426880*r*hi[1],s*hi[2],426880*(r+1)*lo[1],s*lo[2]
    x=ln*10**d//ld;assert un*10**d<(x+1)*ud
    sha=hashlib.sha256(str(x).encode()).hexdigest()
    fields=[("schema","paper9-gmp-native-coordinate-v1"),("formal_status","source_written_unaccepted"),
        ("digits",d),("cutoff",n),("root_bits",bits),("prefix",*a),("next_prefix",*b),
        ("sqrt",r,s),("low",ln,ld),("high",un,ud),("floor",x),("sha",sha)]
    return "".join(" ".join(map(str,f))+"\n" for f in fields),b"P9GCD1\n"+n.to_bytes(4,"big")+bytes(4*(n-1)),str(x),n,bits

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("binary",type=pathlib.Path);a=p.parse_args()
    binary=str(a.binary.resolve());budget=16*1024*1024
    with tempfile.TemporaryDirectory(prefix="p9-native-session-") as tmp:
        root=pathlib.Path(tmp);files={}
        for name,d,fn in (("a",50000,fixture),("b",100000,fixture),("c",99999,fixture),("alt",50000,alternate)):
            r,t,x,n,bits=fn(d);rp=root/(name+".receipt");tp=root/(name+".trace");rp.write_text(r);tp.write_bytes(t)
            files[name]=(rp,tp,d,n,x)
        def args(name):
            r,t,d,_,_=files[name];return [str(r),str(t),"3","0","16",str(d)]
        def run(names,cap):
            start=time.monotonic();proc=subprocess.run([binary,"--session",str(cap),*sum((args(x) for x in names),[])],capture_output=True,text=True,timeout=80)
            return proc,time.monotonic()-start
        names=["a","b","b","a","c","alt","alt","a"]
        cold,ct=run(names,0);warm,wt=run(names,budget)
        assert not cold.returncode,cold.stderr;assert not warm.returncode,warm.stderr
        cr,wr=([json.loads(l) for l in p.stdout.splitlines()] for p in (cold,warm))
        assert len(cr)==len(wr)==len(names)
        for i,(c,w,name) in enumerate(zip(cr,wr,names)):
            _,_,d,n,x=files[name];assert c["result"]==w["result"] and w["result"]["prefixes"][-1]["floor"]==x
            assert c["index"]==w["index"]==i and c["computed"]==n-1 and c["reused"]==c["retained"]==0
            assert w["computed"]+w["reused"]==n-1 and 0<=w["retained"]<=w["peak"]<=budget
        narrow,_=run(names,128*1024)
        assert not narrow.returncode,narrow.stderr
        nr=[json.loads(line) for line in narrow.stdout.splitlines()]
        assert len(nr)==len(cr)
        for c,v in zip(cr,nr):
            assert c["result"]==v["result"] and v["computed"]+v["reused"]==v["result"]["n"]-1
            assert 0<=v["retained"]<=v["peak"]<=128*1024
        assert max(v["peak"] for v in nr)>0
        assert wr[2]["computed"]==wr[3]["computed"]==wr[6]["computed"]==0
        assert wr[5]["mismatches"]>0 and wr[5]["computed"]>0 and wr[7]["mismatches"]>0
        # Warm the exact interval, then corrupt/truncate/append factor bytes,
        # and finally alter a receipt while leaving all cached trace bytes intact.
        rp,tp,d,n,x=files["a"];raw=tp.read_bytes();receipt=rp.read_text()
        bad=[(receipt,raw[:-1]),(receipt,raw+b"x"),(receipt,raw[:11]+b"\xff"*4+raw[15:]),
             (receipt.replace("floor "+x,"floor "+str(int(x)+1)),raw)]
        for i,(r,t) in enumerate(bad):
            br=root/"bad.receipt";bt=root/"bad.trace";br.write_text(r);bt.write_bytes(t);files["bad"]=(br,bt,d,n,x)
            proc,_=run(["a","bad"],budget)
            assert proc.returncode!=0 and len(proc.stdout.splitlines())==1, i
        print("NATIVE_REPLAY_SESSION_PASS",json.dumps(dict(requests=len(names),cold_s=ct,warm_s=wt,
            computed=sum(r["computed"] for r in wr),reused=sum(r["reused"] for r in wr),
            peak_payload=max(r["peak"] for r in wr),refusals=len(bad))),flush=True)
if __name__=="__main__":main()
