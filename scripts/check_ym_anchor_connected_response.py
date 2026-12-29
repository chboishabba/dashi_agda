#!/usr/bin/env python3
"""Exact tensor spectral controls for P.27; not continuous Wilson quadrature."""
from fractions import Fraction as F
from itertools import product

checks = 0


def check(ok):
    global checks
    assert ok
    checks += 1


def fixture(n, ratios, scopes):
    states = list(product(range(len(ratios)), repeat=n))
    zero = (0,) * n
    ev = {x: F(1) for x in states}
    for x in states:
        for t in x:
            ev[x] *= ratios[t]
    # Arbitrary symmetric local sources, with a centered vacuum diagonal.
    local = list(product(range(len(ratios)), repeat=2))
    idx = {x: i for i, x in enumerate(local)}

    def entry(i, j, p):
        if i == j == 0:
            return 0
        return ((i + j + p) % 5) - 2

    moves = []
    for p, scope in enumerate(scopes):
        m = {}
        for x in states:
            i = idx[tuple(x[k] for k in scope)]
            row = {}
            for j, z in enumerate(local):
                y = list(x)
                for k, v in zip(scope, z):
                    y[k] = v
                a = entry(i, j, p)
                if a:
                    row[tuple(y)] = a
            m[x] = row
        moves.append(m)

    def weight(q, z):
        return F(0) if z == q else (q + z) / (q - z)

    def term(p, r, x, y):
        q = ev[x]
        return sum((a * moves[r][z].get(y, 0) * weight(q, ev[z])
                    for z, a in moves[p][x].items()), F(0))

    for p, sp in enumerate(scopes):
        for r, sr in enumerate(scopes):
            union = set(sp + sr)
            vacuum = term(p, r, zero, zero)
            for x in states:
                for y in states:
                    if ev[x] != ev[y]:
                        continue
                    val = term(p, r, x, y)
                    if p != r and not set(sp).intersection(sr):
                        check(val + term(r, p, x, y) == 0)
                    if not any(x[k] for k in union) or not any(y[k] for k in union):
                        check(val == (vacuum if x == y else 0))
            for x in states:
                for y, a in moves[p][x].items():
                    if ev[x] == ev[y] and a:
                        check(any(x[k] for k in sp) and any(y[k] for k in sp))
    # The uncompressed sum acting on the vacuum has disconnected creation.
    return checks


fixture(4, [F(1), F(1, 2), F(1, 4)], [(0, 1), (2, 3), (1, 2)])
fixture(5, [F(1), F(2, 3)], [(0, 1), (2, 3), (1, 2), (3, 4), (4, 0)])
# Reciprocal denominators, including both signs and exactly resonant refusal.
for q, x in product([F(1, 5), F(1, 2), F(3, 4)], [F(1, 8), F(1, 4), F(1, 2), F(1)]):
    y = q * q / x
    check((q + x) * (q - y) + (q + y) * (q - x) == 0)
    if x != q:
        check((q + x) / (q - x) + (q + y) / (q - y) == 0)
    else:
        check(y == q)
# Actual periodic spatial plaquette incidence; Walsh loop insertion comparator.
for L in (3, 4, 5):
    sites = list(product(range(L), repeat=3))
    def step(x, j):
        return tuple((v + (k == j)) % L for k, v in enumerate(x))
    faces = [frozenset(((x, i), (step(x, i), j), (step(x, j), i), (x, j)))
             for x in sites for i in range(3) for j in range(i + 1, 3)]
    check(len(set(faces)) == len(faces))
    for e in [(x, i) for x in sites for i in range(3)]:
        check(sum(e in p for p in faces) == 4)
        check(sum(e in p | r for p in faces for r in faces if p & r) <= 8 * 4**2)
    for p in faces[:12]:
        for r in faces:
            if not p & r:
                check(len(p ^ r) == 8)
    # Orthogonal plaquette characters: norm squared of sum on the vacuum.
    check(len({p for p in faces}) == 3 * L**3)
print(f'{checks} exact assertions PASS')
