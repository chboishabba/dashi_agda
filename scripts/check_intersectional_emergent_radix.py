#!/usr/bin/env python3
"""Synthetic recursive charts; no participant data or authority claim."""
from itertools import product
from collections import Counter

def majority(x):
    return int(sum(x) >= 2)

def nested(x):
    while len(x) > 1:
        x = tuple(majority(x[i:i+3]) for i in range(0, len(x), 3))
    return x[0]

def summary(x):
    return sum(x), min(x), max(x)

# Named capability actions: a self-loop per enabled address. The full
# admissible trace language is determined by its singleton traces.
# Equal coarse summaries may hide a loss and a gain at different addresses.
for depth, expected in [(1,(0,12)), (2,(54,48108))]:
    n = 3**depth
    states = tuple(product(range(2), repeat=n))
    wrong = sum(nested(x) != int(sum(x)>n//2) for x in states)
    hidden = 0
    for x,y in product(states, repeat=2):
        # Preserve each original enabled address, not total count.
        preserves = all(a <= b for a,b in zip(x,y))
        if summary(x) == summary(y) and x != y:
            assert not preserves
            hidden += 1
    assert (wrong,hidden) == expected
    print('depth',depth,'states',len(states),'majority mismatches',wrong,
          'ordered equal-summary capability losses',hidden)

# Exact multiplicities of recursive majority, independent of brute force.
dist = Counter({(0,0):1,(1,1):1})
expected_wrong = (0,54,26174880,604586560979939399528400)
for depth, want in enumerate(expected_wrong,1):
    nxt = Counter()
    for ((n1,m1),w1),((n2,m2),w2),((n3,m3),w3) in product(dist.items(),repeat=3):
        nxt[n1+n2+n3,majority((m1,m2,m3))] += w1*w2*w3
    dist = nxt
    n = 3**depth
    assert sum(dist.values()) == 2**n
    wrong = sum(w for (k,m),w in dist.items() if m != int(k>n//2))
    assert wrong == want
    print('distribution depth',depth,'mismatch',wrong,'/',2**n)

# Downward permission is independently restricted at each leaf, never
# manufactured from an ancestor or sibling's approval. Two levels of gates.
checks=0
for leaf in product(range(2),repeat=9):
    for parent in product(range(2),repeat=3):
        for root in range(2):
            direct = tuple(a & parent[i//3] & root for i,a in enumerate(leaf))
            sequential = tuple(a & parent[i//3] for i,a in enumerate(leaf))
            sequential = tuple(a & root for a in sequential)
            assert sequential == direct
            assert all(b<=a for a,b in zip(leaf,direct))
            checks += 1
assert checks == 8192
print('PASS',checks,'two-level authority gate cases')
