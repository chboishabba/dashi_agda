#!/usr/bin/env python3
"""Synthetic controls mirroring Cybersyn and POSIWID donor states; not empirical or Agda acceptance."""
from itertools import product

def sufficient(o,q):
    return all(o[x]!=o[y] or q[x]==q[y] for x,y in product(range(len(o)),repeat=2))

def main():
    community_signal=(0,0,1)
    community_rule=(1,1,0)
    community_after=(2,2,2)
    investor_signal=(0,0,0)
    investor_after=(0,1,2)
    outcome=(0,1,2)
    assert sufficient(community_signal,community_rule)
    assert not sufficient(community_signal,outcome)
    assert sufficient(community_signal,community_after)
    assert not sufficient(investor_signal,investor_after)
    W=list(product(range(2),repeat=2))
    assert not sufficient([g for g,c in W],[c for g,c in W])
    assert sufficient(W,[c for g,c in W])
    states=range(3)
    maps=list(product(range(2),repeat=3))
    steps=list(product(range(3),repeat=3))
    decoders=list(product(range(2),repeat=2))
    count=admitted=0
    for o,t,q in product(maps,steps,maps):
        after=tuple(q[t[x]] for x in states)
        f=any(all(after[x]==d[o[x]] for x in states) for d in decoders)
        assert f==sufficient(o,after)
        count+=1
        admitted+=f
    assert (count,admitted)==(1728,1080)
    print(f"PASS: 6 fixture assertions; {count} temporal configurations; {admitted} admitting a decoder")

if __name__=="__main__":
    main()
