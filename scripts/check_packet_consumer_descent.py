#!/usr/bin/env python3
"""Exact finite controls for packet images and future sufficiency, not Agda checking."""
from itertools import product

B = (0, 1)
MAPS = tuple(product(B, repeat=2))
SETS = (frozenset([0]), frozenset([1]), frozenset(B))


def image(f, xs):
    return frozenset(f[x] for x in xs)


def orbit(fs, seed):
    seen = set()
    c, x = 0, seed
    while (c, x) not in seen:
        seen.add((c, x))
        c, x = (c + 1) % 3, fs[c][x]
    return tuple(frozenset(x for d, x in seen if d == c) for c in range(3))


def coherent(fs, packet):
    return all(image(fs[c], packet[c]) == packet[(c + 1) % 3] for c in range(3))


def selectors(fs, packet):
    return [s for s in product(*packet) if all(fs[c][s[c]] == s[(c + 1) % 3] for c in range(3))]


natural = roots = packets = lifted = 0
for fine in product(MAPS, repeat=3):
    coherent_fine = [p for p in product(SETS, repeat=3) if coherent(fine, p)]
    for obs in product(MAPS, repeat=3):
        factors = [[g for g in MAPS if all(g[obs[c][x]] == obs[(c+1)%3][fine[c][x]] for x in B)] for c in range(3)]
        for coarse in product(*factors):
            natural += 1
            for seed in B:
                p = orbit(fine, seed)
                q = orbit(coarse, obs[0][seed])
                assert q == tuple(image(obs[c], p[c]) for c in range(3))
                roots += 1
            for p in coherent_fine:
                q = tuple(image(obs[c], p[c]) for c in range(3))
                assert coherent(coarse, q)
                packets += 1
                if all(len(p[c]) == len(q[c]) for c in range(3)):
                    for s in selectors(coarse, q):
                        lifted_s = tuple(next(x for x in p[c] if obs[c][x] == s[c]) for c in range(3))
                        assert lifted_s in selectors(fine, p)
                        lifted += 1

# Actual binary flip triangle: visible universal, no fine selector.
fine = ((0,1), (0,1), (1,0))
p = (frozenset(B),)*3
assert coherent(fine,p) and not selectors(fine,p)
assert selectors(((0,0),)*3, (frozenset([0]),)*3) == [(0,0,0)]

# Actual C3 phase action: present unit flag has 2 classes; future flag resolves all 3.
phase = range(3)
unit = lambda x: x == 0
advance = lambda x: (x+1)%3
profile = lambda x: (unit(x),unit(advance(x)))
assert unit(1) == unit(2) and unit(advance(1)) != unit(advance(2))
assert len(set(map(profile,phase))) == 3
# All 27 three-valued code maps: both consumers factor iff code is injective.
for code in product(phase, repeat=3):
    safe = all(code[x]!=code[y] or profile(x)==profile(y) for x,y in product(phase,repeat=2))
    assert safe == (len(set(code))==3)
print(f'PASS: {natural} natural diagrams; {roots} root images; {packets} packet images; {lifted} selector lifts; 27 C3 codes')
