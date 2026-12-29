#!/usr/bin/env python3
"""Finite exact-integer model of P9FOREST2 shared source replay.

Models interval incidence and signed cross-GCD arithmetic only; not the
native codec, valuation/SPF implementation, Vulkan, timing or kernel proof.
Memoized midpoint is a value oracle; counters count logical replay joins.
"""
from math import gcd
from functools import lru_cache
from random import Random

A = 13591409
B = 545140134
C = 640320**3

def leaf(a):
    p = 1 if not a else -24*(2*a-1)*(6*a-5)*(6*a-1)
    q = 1 if not a else C*a**3
    return p, q, (A+B*a)*p

def join(l, r):
    p, q, t = l
    P, Q, T = r
    g = gcd(p, Q)
    p //= g
    Q //= g
    return p*P, q*Q, t*Q+p*T

@lru_cache(None)
def midpoint(a, b):
    if b-a == 1:
        return leaf(a)
    m = (a+b)//2
    return join(midpoint(a, m), midpoint(m, b))

def boundary(a, b):
    p = 1 << ((b-a-1).bit_length()-1)
    while a % p:
        p //= 2
    return a+p

def replay(a, b, checked, stats):
    if (a, b) in checked:
        stats[1] += b-a-1
        return checked[a, b]
    if b-a <= 256:
        stats[0] += b-a-1
        return midpoint(a, b)
    m = boundary(a, b)
    l = replay(a, m, checked, stats)
    r = replay(m, b, checked, stats)
    stats[0] += 1
    return join(l, r)

def main():
    rng = Random(369)
    counts = [0, 0, 0, 0]
    for _ in range(50):
        high = rng.choice([512, 1024, 2048, 4096])
        keys = [(a, a+d) for d in [256, 512, 1024, 2048, 4096]
                for a in range(0, high-d+1, d) if rng.random() < .65]
        keys.sort(key=lambda k: (k[1]-k[0], k))
        checked = {}
        stats = [0, 0]
        for a, b in keys + [(0, rng.randrange(1, high+1))]:
            before = sum(stats)
            value = replay(a, b, checked, stats)
            assert value == midpoint(a, b)
            assert sum(stats)-before == b-a-1
            checked[a, b] = value
            counts[0] += 1
        counts[1] += stats[0]
        counts[2] += stats[1]
        counts[3] += sum(stats)
    assert counts == [526, 107850, 224548, 332398], counts
    print("MODEL_PASS entries=%d fresh=%d reused=%d logical=%d" % tuple(counts), flush=True)

if __name__ == "__main__":
    main()
