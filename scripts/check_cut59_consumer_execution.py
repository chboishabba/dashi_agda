#!/usr/bin/env python3
"""Public weighted-branch reference checks; no cryptographic task execution."""
from itertools import product
from random import Random


def summarize(xs):
    return tuple(sum(w for b, w in xs if b == j) for j in (0, 1))


def expand(xs, l, r):
    return [(j, v) for b, w in xs for j, v in ((b, w*l), (1-b, w*r))]


def update(p, l, r):
    return l*p[0]+r*p[1], r*p[0]+l*p[1]


def main():
    rng = Random(59)
    checks = stages = cases = 0
    for n in range(10):
        for _ in range(48):
            xs = [(rng.randrange(2), rng.randrange(6)) for _ in range(rng.randrange(1, 5))]
            p = summarize(xs)
            initial_n, initial_mass = len(xs), sum(p)
            factors = 1
            mults = 0
            for i in range(n):
                l, r = rng.randrange(7), rng.randrange(7)
                mults += 2*len(xs)
                xs = expand(xs, l, r)
                p = update(p, l, r)
                factors *= l+r
                assert summarize(xs) == p
                assert len(xs) == initial_n*2**(i+1)
                assert sum(p) == initial_mass*factors
                assert mults == 2*initial_n*(2**(i+1)-1)
                checks += 4
                stages += 1
            cases += 1
    # Exhaustive one-step tests include zero mass and empty histories.
    local_cases = 0
    alphabet = tuple(product(range(2), range(3)))
    for n in range(4):
        for xs in product(alphabet, repeat=n):
            for l, r in product(range(3), repeat=2):
                assert summarize(expand(xs,l,r)) == update(summarize(xs),l,r)
                checks += 1
                local_cases += 1
    # Equal mass does not imply equal history or equal coherent readout.
    assert summarize([(0,1),(1,1)]) == summarize([(1,1),(0,1)])
    assert [(0,1),(1,1)] != [(1,1),(0,1)]
    a, b = (1,1), (1,-1)
    sq = lambda x: tuple(v*v for v in x)
    mix = lambda x: (x[0]+x[1], x[0]-x[1])
    assert sq(a) == sq(b) and sq(mix(a)) != sq(mix(b))
    checks += 3
    print(f'PASS {checks} assertions; {cases} multi-stage cases; {stages} stage checks; {local_cases} exhaustive local cases; history and phase collision controls')
    # Compressed-only scaling; no claim of explicit baseline execution here.
    p = (1,0)
    for _ in range(256):
        p = update(p,2,3)
    assert sum(p) == 5**256
    print(f'256-stage compressed-only control: 2 cells, {max(v.bit_length() for v in p)} bits per largest weight, 1024 multiplies, 512 adds; explicit branch count 2^256 (derived, not allocated)')


if __name__ == '__main__':
    main()
