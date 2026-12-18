#!/usr/bin/env python3
"""Finite controls for recursive summary decoding; not Agda or empirical acceptance."""
from itertools import product
from collections import defaultdict

BITS = (0, 1)

def groups(worlds, observer, consumer):
    out = defaultdict(set)
    for w in worlds:
        out[observer(w)].add(consumer(w))
    return out

def main():
    worlds = tuple(product(BITS, repeat=5))
    coarse = lambda w: ((1,w[3]),(1,w[4]),w[2])
    alignment = lambda w: int(w[0]==w[1])
    conflict = lambda w: w[2] & alignment(w)
    current = lambda w: (coarse(w),conflict(w))
    future = alignment
    g = groups(worlds,coarse,conflict)
    h = groups(worlds,lambda w:(coarse(w),alignment(w)),conflict)
    j = groups(worlds,current,future)
    k = groups(worlds,lambda w:(current(w),alignment(w)),future)
    assert len(g)==8 and sum(len(s)>1 for s in g.values())==4
    assert len(h)==16 and all(len(s)==1 for s in h.values())
    assert len(j)==12 and sum(len(s)>1 for s in j.values())==4
    assert len(k)==16 and all(len(s)==1 for s in k.values())
    for w in worlds:
        assert conflict(w)==(w[2] & alignment(w))
        assert future(w)==conflict((w[0],w[1],1,w[3],w[4]))
    # Binary depth-two trees: three leaf observations, two interface maps,
    # eight representative Boolean merge functions; evaluate both direct
    # node semantics and the recursively constructed decoder on every world.
    maps=tuple(product(BITS,repeat=2))
    merges=(lambda a,b,s:0, lambda a,b,s:1, lambda a,b,s:a,
            lambda a,b,s:b, lambda a,b,s:s, lambda a,b,s:a^b^s,
            lambda a,b,s:a&b&s, lambda a,b,s:int(a+b+s>=2))
    cases=0
    for a,b,c,s,t,f,g in product(maps,maps,maps,maps,maps,merges,merges):
        observed=[]; outputs=[]
        for w in BITS:
            raw=(((a[w],b[w]),s[w]),c[w],t[w])
            ((x,y),i),z,jj=raw
            decoded=g(f(x,y,i),z,jj)
            direct=g(f(a[w],b[w],s[w]),c[w],t[w])
            assert decoded==direct
            observed.append(raw);outputs.append(direct)
        assert observed[0]!=observed[1] or outputs[0]==outputs[1]
        cases+=1
    assert cases==65536
    print(f'PASS: {len(worlds)} interface states; 4 current and 4 future ambiguous fibres; 16 refined fibres each; {cases} depth-two configurations')

if __name__=='__main__':
    main()
