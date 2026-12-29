"""Opt-in original CNF mixed proof adapter. No implicit F3 coercion.

The Node kernel owns its source verification. Reserve solve and a second
replay separately. Process timeout is a refusal, never a contradiction.
"""
import json
import subprocess
from pathlib import Path

KERNEL = Path(__file__).with_name("check_pnp_mixed_source_certificate_20261129.js")


def mixed_original(F, n, cap, proposed=None, seconds=5, compact=False):
    if not isinstance(n, int) or n < 0 or any(
        not isinstance(l, int) or not 1 <= abs(l) <= n for c in F for l in c
    ):
        raise ValueError("original source")
    if not isinstance(cap, int) or not 0 <= cap < 2**53 or seconds <= 0:
        raise ValueError("allowance")
    def unknown(reason):
        return dict(status="UNKNOWN", route="mixed_source", reason=reason, used=cap)
    if cap == 0:
        return unknown("budget")
    def call(mode, obj):
        p = subprocess.run(
            ["node", str(KERNEL), mode], input=json.dumps(obj),
            text=True, capture_output=True, check=True, timeout=seconds)
        return json.loads(p.stdout)
    a = 2*cap//3
    obj = dict(n=n, F=F, cap=a)
    if proposed is not None and not compact:
        obj["rows"] = [dict(ids=[i+1 for i in ids], b=b) for ids,b in proposed]
    try:
        q = call("--solve-compact" if compact else "--solve", obj)
        used = q.get("work")
        if not isinstance(used, int) or not 0 <= used <= a:
            return unknown("invalid producer accounting")
        if q["status"] == "WITNESS":
            x = int(q["witness"])
            if not 0 <= x < 1 << n:
                return unknown("witness range")
            w = tuple((x >> i) & 1 for i in range(n))
            if not all(any(w[abs(l)-1] == int(l > 0) for l in c) for c in F):
                return unknown("original witness rejected")
            return dict(status="WITNESS", route="mixed_source", witness=w,
                        used=used, stats=q["stats"], compression=q.get("compression"))
        if q["status"] != "EMPTY":
            return unknown("producer refusal")
        r = call("--verify", dict(n=n,F=F,cap=cap-a,receipt=q["receipt"]))
        if r["status"] != "VERIFIED" or not isinstance(r["work"],int) or not 0 <= r["work"] <= cap-a:
            return unknown("replay refused")
        return dict(status="EMPTY", route="mixed_source", receipt=q["receipt"],
                    used=used+r["work"], stats=q["stats"], replay=r, compression=q.get("compression"))
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError):
        return unknown("process or receipt failure")



def owner_original(F,n,cap,seconds=5,delayed_root=False,collective_exchange=False,hall_exchange=False):
    """Actual §164 mode10 witness-only bypass. Keep original CNF replay
    outside the Node producer as well; no empty publication on exhaustion."""
    if not isinstance(n,int) or n<0 or any(
        not isinstance(l,int) or not 1<=abs(l)<=n for c in F for l in c
    ):raise ValueError('original source')
    if not isinstance(cap,int) or not 0<=cap<2**53 or seconds<=0:
        raise ValueError('allowance')
    def unknown(reason):
        return dict(status='UNKNOWN',route='owner_original',reason=reason,used=cap)
    bill=1+n+sum(1+len(c) for c in F)
    if bill>=cap:return unknown('budget')
    try:
        p=subprocess.run(['node',str(Path(__file__).with_name('check_pnp_owner_partition_repair_20261210.js')),'--original-witness'],
                         input=json.dumps(dict(n=n,F=F,cap=cap-bill,delayedRoot=bool(delayed_root),collectiveExchange=bool(collective_exchange),hallExchange=bool(hall_exchange))),
                         text=True,capture_output=True,check=True,timeout=seconds)
        q=json.loads(p.stdout);used=q.get('work')
        if not isinstance(used,int) or not 0<=used<=cap-bill:return unknown('invalid producer accounting')
        if q['status']!='WITNESS':return unknown(q.get('reason','producer refusal'))
        x=tuple(q['witness'])
        if len(x)!=n or any(type(b) is not int or b not in (0,1) for b in x) or not all(any(x[abs(l)-1]==int(l>0) for l in c) for c in F):
            return unknown('original witness rejected')
        return dict(status='WITNESS',route='owner_original',witness=x,used=used+bill,producer={k:v for k,v in q.items() if k!='witness'})
    except (OSError,subprocess.SubprocessError,ValueError,KeyError,TypeError):
        return unknown('process or receipt failure')


def main():
    # Hidden parity pin: z+a+b=1, a+b=1 => z=0. A disjoint
    # capacity system is impossible only after the pin is consumed.
    from itertools import combinations, product
    def parity(ids,b):
        return [tuple(-i if x else i for i,x in zip(ids,v))
                for v in product((0,1),repeat=len(ids)) if sum(v)%2!=b]
    h=4; p=h+1; n=p*h
    F=[list(range(i*h+1,(i+1)*h+1)) for i in range(p)]
    F += [[-i*h-j,-k*h-j] for j in range(1,h+1) for i,k in combinations(range(p),2)]
    H=[]
    for i in range(p):
        z,a,b=n+1,n+2,n+3;n+=3
        F[i].append(z);F+=parity((a,b),1)+parity((z,a,b),1)
        H.extend((((a-1,b-1),1),((z-1,a-1,b-1),1)))
    q=mixed_original(F,n,10**7,H)
    assert q["status"]=="EMPTY" and q["replay"]["status"]=="VERIFIED"
    assert q["stats"]["hall"]==1 and q["stats"]["splits"]==0
    assert mixed_original(F,n,0)["status"]=="UNKNOWN"
    assert mixed_original([[1]],1,100000)["witness"]==(1,)
    from check_pnp_certified_residual import dispatch
    q=dispatch(F,n,(),(),(),10**8,mixed_budget=10**7)
    assert q["status"]=="EMPTY" and q["route"]=="mixed_source"
    assert q["charges"]["mixed_source"]==10**7
    print("mixed source adapter and dispatcher PASS")


if __name__=="__main__":
    main()
