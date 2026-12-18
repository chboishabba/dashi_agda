#!/usr/bin/env python3
"""Finite sheaf/overlap/future and dependency controls; not Agda acceptance."""
from itertools import product
from collections import defaultdict

def main():
    B=(0,1)
    local=list(product(B,repeat=2))
    pairs=list(product(local,repeat=2))
    worlds=list(product(B,repeat=3))
    good=[(l,r) for l,r in pairs if l[1]==r[0]]
    assert len(good)==8
    for l,r in good:
        candidates=[w for w in worlds if w[:2]==l and w[1:]==r]
        assert candidates==[(l[0],l[1],r[1])]
    assert all(not any(w[:2]==l and w[1:]==r for w in worlds)
               for l,r in pairs if l[1]!=r[0])
    g=defaultdict(set)
    for l,r in pairs:
        g[(l[0],r[1])].add(l[1]==r[0])
    assert len(g)==4 and all(len(s)==2 for s in g.values())

    # All binary summaries on four local states, all binary decoders.
    maps=list(product(B,repeat=4))
    dec=list(product(B,repeat=2))
    checks=admitted=0
    for a,b,d,e in product(maps,maps,dec,dec):
        checks+=1
        if not all(d[a[i]]==l[1] and e[b[i]]==l[0]
                   for i,l in enumerate(local)):
            continue
        admitted+=1
        for i,l in enumerate(local):
            for j,r in enumerate(local):
                assert (d[a[i]]==e[b[j]])==(l[1]==r[0])
    assert (checks,admitted)==(4096,4)
    print(f"overlap: {len(pairs)} pairs, {len(good)} compatible, {checks} decoder configurations, {admitted} admitted")

    # Toy hold/publish-future transitions; unbounded proof is separate.
    tracechecks=0
    for depth in range(9):
        for actions in product(B,repeat=depth):
            def run(w):
                for a in actions:
                    if a:
                        w=(w[0],w[2],w[2])
                return w
            for l,r in product(worlds,repeat=2):
                if l[1:]==r[1:]:
                    assert run(l)[1:]==run(r)[1:]
                tracechecks+=1
    assert tracechecks==32704
    assert (0,1,0)[1]==(1,1,1)[1] and (0,1,0)[2]!=(1,1,1)[2]
    print(f"trace: {tracechecks} ordered-pair/trace configurations; depth 0..8")

    edges={0:{1},1:{2},2:set(),3:set()}
    seen={0}
    frontier=[0]
    while frontier:
        for x in edges[frontier.pop()]-seen:
            seen.add(x)
            frontier.append(x)
    assert seen=={0,1,2}
    print("dependency:",seen)

if __name__=="__main__":
    main()
