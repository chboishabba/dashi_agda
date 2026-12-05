#!/usr/bin/env python3
"""Independent compact receipt fixtures and adversarial native replay controls."""
import argparse
import hashlib
import json
import math
import pathlib
import statistics
import subprocess
import sys
import tempfile
import time

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

A, B, C = 13591409, 545140134, 640320**3

def leaf(k):
    p = -24*(2*k-1)*(6*k-5)*(6*k-1) if k else 1
    q = C*k**3 if k else 1
    return p, q, p*(A+B*k)

def join(l, r):
    p,q,t=l; P,Q,T=r
    return p*P,q*Q,t*Q+p*T

def fixture(d):
    n=d//14+2; bits=math.ceil(d*math.log2(10))+64; chunks=[]
    def walk(a,b):
        if b-a==1: return leaf(a)
        m=(a+b)//2; l=walk(a,m); r=walk(m,b); g=math.gcd(l[0],r[1])
        buf=g.to_bytes((g.bit_length()+7)//8,"big") if g!=1 else b""
        chunks.append(len(buf).to_bytes(4,"big")+buf)
        return join((l[0]//g,l[1],l[2]),(r[0],r[1]//g,r[2]))
    a=walk(0,n); b=join(a,leaf(n)); s=1<<bits; r=math.isqrt(10005*s*s)
    lo,hi=(a,b) if a[2]*b[1]<=b[2]*a[1] else (b,a)
    ln,ld,un,ud=426880*r*hi[1],s*hi[2],426880*(r+1)*lo[1],s*lo[2]
    x=ln*10**d//ld
    if not un*10**d<(x+1)*ud: raise ValueError("fixture not admitted")
    h=hashlib.sha256(str(x).encode()).hexdigest()
    fields=[("schema","paper9-gmp-native-coordinate-v1"),("formal_status","source_written_unaccepted"),
        ("digits",d),("cutoff",n),("root_bits",bits),("prefix",*a),("next_prefix",*b),
        ("sqrt",r,s),("low",ln,ld),("high",un,ud),("floor",x),("sha",h)]
    text="".join(" ".join(map(str,f))+"\n" for f in fields)
    trace=b"P9GCD1\n"+n.to_bytes(4,"big")+b"".join(chunks)
    return text,trace,str(x),n,bits

def controls(r,t,n):
    ds=[0,16,128]
    def mutate(key,i=0):
        rows=[l.split() for l in r.splitlines()]; row=next(v for v in rows if v[0]==key)
        row[i+1]=str(int(row[i+1])+1)
        return "\n".join(" ".join(v) for v in rows)+"\n"
    out=[(r,t[:-1],ds),(r,t+b"x",ds),(r,b"X"+t[1:],ds),
        (r,t[:7]+(n+1).to_bytes(4,"big")+t[11:],ds),(r,t[:11]+b"\xff"*4+t[15:],ds),
        (r,t[:11]+b"\0\0\0\1\1"+t[15:],ds),(r,t[:11]+b"\0\0\0\1\0"+t[15:],ds),
        (r+"floor 3\n",t,ds),(r.replace("source_written_unaccepted","accepted"),t,ds),
        (r.replace("digits 128","digits 0128"),t,ds),(r,t,[0,128,128]),(r,t,[0,16]),(r,t,[0,129])]
    for k,arity in (("prefix",3),("next_prefix",3),("sqrt",2),("low",2),("high",2),("floor",1),("root_bits",1)):
        for i in range(arity): out.append((mutate(k,i),t,ds))
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary",type=pathlib.Path)
    p.add_argument("--reference",action="store_true",help="compare the original Python proof owner")
    p.add_argument("--fixtures",type=pathlib.Path,help="original producer fixture directory")
    p.add_argument("--digits",type=int,nargs="+",default=[0,1,16,32,128,512,1024,3000,10000,50000,100000])
    p.add_argument("--reps",type=int,choices=(1,3,5),default=1)
    a=p.parse_args(); binary=a.binary.resolve()
    if a.reference:
        import paper9_native_receipt_to_agda as reference
    with tempfile.TemporaryDirectory(prefix="paper9-replay-regression-") as tmp:
        root=pathlib.Path(tmp);rp=root/"receipt";tp=root/"trace"
        def run(ds):
            return subprocess.run([str(binary),str(rp),str(tp),*map(str,ds)],capture_output=True,text=True,timeout=80)
        def check(r,t,d,x,n,bits):
            rp.write_text(r);tp.write_bytes(t);ds=sorted({0,min(16,d),d//2,d})
            want=dict(digits=d,n=n,bits=bits,sha256=hashlib.sha256(x.encode()).hexdigest(),
                prefixes=[dict(depth=j,floor=x[:j+1],sha256=hashlib.sha256(x[:j+1].encode()).hexdigest()) for j in ds])
            native=[];python=[]
            for i in range(a.reps):
                # Alternate order. The native measurement includes process
                # startup; Python is measured in-process, conservatively.
                for engine in (("native","python") if i%2==0 else ("python","native")):
                    if engine=="python" and not a.reference: continue
                    start=time.monotonic()
                    if engine=="native":
                        proc=run(ds)
                        if proc.returncode: raise ValueError(proc.stderr)
                        got=json.loads(proc.stdout);native.append(time.monotonic()-start)
                    else:
                        doc=reference.parse_native(rp.read_text(),tp)
                        got={k:doc[k] for k in ("digits","n","bits","sha256")}
                        got["prefixes"]=reference.prefixes(doc,ds);python.append(time.monotonic()-start)
                    if got!=want: raise ValueError("replay mismatch")
            print("NATIVE_REPLAY_MATCH",json.dumps(dict(digits=d,factors=n-1,native_s=statistics.median(native),
                python_s=statistics.median(python) if python else None,reps=a.reps)),flush=True)
        for d in a.digits:
            r,t,x,n,bits=fixture(d);check(r,t,d,x,n,bits)
        if a.fixtures:
            for path in sorted(a.fixtures.glob("*.receipt")):
                r=path.read_text();rows=dict((x.split()[0],x.split()[1:]) for x in r.splitlines());d=int(rows["digits"][0])
                check(r,path.with_suffix(".trace").read_bytes(),d,rows["floor"][0],int(rows["cutoff"][0]),int(rows["root_bits"][0]))
        r,t,_,n,_=fixture(128);bad=controls(r,t,n)
        for i,(r,t,ds) in enumerate(bad):
            rp.write_text(r);tp.write_bytes(t);proc=run(ds)
            if proc.returncode==0 or proc.stdout: raise ValueError("admitted malformed input "+str(i))
        # Canonical integer grammar also covers expanded zero-depth receipts
        # and command-line index/session budget tokens. Negative zero is
        # numerically harmless but is not a canonical literal coordinate.
        r,t,_,_,_=fixture(0);tp.write_bytes(t);rp.write_text(r)
        for args in (["-0"], ["--session","-0",str(rp),str(tp),"1","0"]):
            argv=[str(binary),*args] if args[0]=="--session" else [str(binary),str(rp),str(tp),*args]
            proc=subprocess.run(argv,capture_output=True,text=True,timeout=80)
            if proc.returncode==0 or proc.stdout: raise ValueError("admitted negative-zero index")
        rp.write_text(r.replace("digits 0\n","digits -0\n"));proc=run([0])
        if proc.returncode==0 or proc.stdout: raise ValueError("admitted negative-zero receipt")
        print("NATIVE_REPLAY_REFUSAL_PASS controls="+str(len(bad)+3),flush=True)

if __name__=="__main__":
    main()
