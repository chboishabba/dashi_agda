#!/usr/bin/env python3
"""Finite audit countercontrols; not Agda kernel acceptance or empirical evidence."""
from itertools import product
from collections import Counter

# pending, deferred, reviewed x independently observed participant access
W = tuple(product(range(3), range(2)))
def sufficient(o, q):
    return all(o(x) != o(y) or q(x) == q(y) for x, y in product(W, repeat=2))
def processed(w):
    return int(w[0] != 0)
def closed(w):
    return int(w[0] == 2)
def access(w):
    return w[1]
def refined(w):
    return processed(w), w[0]

def main():
    assert not sufficient(processed, closed)
    assert sufficient(refined, closed)
    assert not sufficient(refined, access)
    # Exhaust all maps between binary worlds/observations and both decoders.
    D = range(2)
    maps = tuple(product(D, repeat=2))
    total = admitted = 0
    for o0, o1, o2, t, u, d, e in product(maps, repeat=7):
        total += 1
        if all(o1[t[x]] == d[o0[x]] and o2[u[x]] == e[o1[x]] for x in D):
            assert all(o2[u[t[x]]] == e[d[o0[x]]] for x in D)
            admitted += 1
    assert total == 16384 and admitted == 1664
    # Additional distribution-level triadic negative control. Not the
    # source's reciprocal/coercive semantics; parity is a synthetic witness.
    bits = tuple(product(D, repeat=3))
    even = [x for x in bits if sum(x) % 2 == 0]
    odd = [x for x in bits if sum(x) % 2 == 1]
    for i, j in ((0, 1), (1, 2), (2, 0)):
        assert Counter((x[i], x[j]) for x in even) == Counter((x[i], x[j]) for x in odd)
    assert set(even).isdisjoint(odd)
    print(f"PASS: {total} temporal configurations, {admitted} admitted; 3 audit and 4 parity assertions")

if __name__ == "__main__":
    main()
