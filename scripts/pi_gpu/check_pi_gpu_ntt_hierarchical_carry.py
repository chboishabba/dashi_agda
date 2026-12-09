#!/usr/bin/env python3
"""Ordered recursive block prefix, independently compared to sequential maps.
All 27 maps on the three-element carry domain, not only monotone maps.
"""
import random

def compose(f,g):
    return tuple(f[i] for i in g)

def local(xs):
    out=[]; cur=(0,1,2)
    for f in xs:
        cur=compose(f,cur); out.append(cur)
    return out

def hierarchical(xs):
    blocks=[local(xs[i:i+256]) for i in range(0,len(xs),256)]
    summaries=[b[-1] for b in blocks]
    if len(blocks)==1:
        return blocks[0],1
    subs=[local(summaries[i:i+256]) for i in range(0,len(summaries),256)]
    super_prefix=local([s[-1] for s in subs])
    prefix=[]
    for i,s in enumerate(subs):
        prefix.extend(s if i==0 else [compose(f,super_prefix[i-1]) for f in s])
    out=[]
    for i,b in enumerate(blocks):
        out.extend(b if i==0 else [compose(f,prefix[i-1]) for f in b])
    return out,3 if len(subs)==1 else 5

def main():
    rng=random.Random(369); count=0
    for n in (1,2,3,255,256,257,511,512,513,8193,65535,65536,65537,1048578):
        xs=[tuple(rng.randrange(3) for _ in range(3)) for _ in range(n)]
        got,dispatches=hierarchical(xs)
        expected=1 if n<=256 else 3 if n<=65536 else 5
        if got!=local(xs) or dispatches!=expected: raise ValueError("hierarchical ordered prefix mismatch")
        count+=n
        print("CRT_CARRY_STAGE columns="+str(n)+" prefix_dispatches="+str(dispatches),flush=True)
    print("HIERARCHICAL_CARRY_PASS columns="+str(count),flush=True)

if __name__=="__main__":
    main()
