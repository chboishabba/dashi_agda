#!/usr/bin/env python3
"""Synthetic arithmetic oracle; not Agda kernel or MPC acceptance."""
from itertools import product
from collections import Counter

def main():
    trits = (-1, 0, 1)
    raw = list(product((0, 1), repeat=2))
    count = 0
    for (m, c), (n, d) in product(raw, repeat=2):
        x, y = m * (1 - 2 * c), n * (1 - 2 * d)
        M, D, S = m * n, m * n * (c ^ d), x * y
        assert M == abs(x) * abs(y) and S + 2 * D == M
        count += 1
    print("raw coordinate pairs", count)
    V = list(product(trits, repeat=3))
    hist = Counter()
    vcount = 0
    for x, y in product(V, repeat=2):
        M = sum(abs(a*b) for a,b in zip(x,y))
        D = sum(a*b == -1 for a,b in zip(x,y))
        S = sum(a*b for a,b in zip(x,y))
        assert S + 2*D == M
        hist[M,D] += 1
        vcount += 1
    print("27-cube pairs", vcount, "score classes", len(hist))
    h = Counter({(0,0):1})
    for _ in range(3):
        k = Counter()
        for (m,d),v in h.items():
            for (n,e),w in hist.items():
                k[m+n,d+e] += v*w
        h = k
    assert sum(h.values()) == 3**18
    print("9-coordinate pair multiplicity", sum(h.values()), "score classes",len(h))
    checks = 0
    for M,D in h:
        S = M-2*D
        for b in range(1,21):
            for a in range(b+1):
                assert (M>0 and b*D<a*M) == (M>0 and b*S>(b-2*a)*M)
                checks += 1
    print("strict threshold checks", checks)
    checks = 0
    for M,D in h:
        for b in range(1,11):
            for a in range(b+1):
                f = a*M-b*D
                for k in range(5):
                    for m in range(k+1):
                        for d in range(m+1):
                            g = f+a*m-b*d
                            assert f-k*(b-a)<=g<=f+k*a
                            checks += 1
    print("completion interval checks", checks)
    assert 12800 == 1422*9+2

if __name__ == "__main__":
    main()
