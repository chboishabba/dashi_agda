#!/usr/bin/env python3
"""P.28 exact rational grouped transfer mixed derivative controls."""
from fractions import Fraction as F
from itertools import product

count = 0

def check(x):
    global count
    assert x
    count += 1

# Finite tensor comparator with genuine split same-energy sectors.
# Exact ratios are positive and below one; the integer labels model Casimir.
for beta in (16, 32, 64, 128):
    energies = (0, 1, 2, 2, 3)
    ratios = tuple(1 - F(e, beta) + F(j*j, 8*beta*beta)
                   for j, e in enumerate(energies))
    states = list(product(range(len(energies)), repeat=2))
    val = {x: ratios[x[0]] * ratios[x[1]] for x in states}
    band = {x: energies[x[0]] + energies[x[1]] for x in states}
    for x, y in product(states, repeat=2):
        if band[x] != band[y]:
            check(abs(val[x] - val[y]) >= F(1, 4*beta))
            continue
        a, b = val[x], val[y]
        u, v = (y[0], x[1]), (x[0], y[1])
        z, w = val[u], val[v]
        check(z*w == a*b)
        inside = band[u] == band[x]
        check(inside == (band[v] == band[x]))
        if inside:
            # The mixed transfer term survives in-band; the tensor log
            # splits into a sum, not a product. Never invert this block.
            check(energies[x[0]] == energies[y[0]])
            check(energies[x[1]] == energies[y[1]])
            continue
        check(all(d != 0 for d in (a-z, a-w, b-z, b-w)))
        correction = sum((t/(a-t)+t/(b-t) for t in (z,w)), F(0))/2
        check(correction == -1)
        check(1 + correction == 0)

# Denominator-cleared four-term identity for unequal external eigenvalues.
for a, b, z in product((F(1,2), F(2,3), F(3,4)), repeat=3):
    w = a*b/z
    check(z*(b-w)+w*(a-z)+(a-z)*(b-w) == a*b-z*w)
    if z not in (a,b):
        check(z/(a-z)+w/(b-w) == -1)
        check(w/(a-w)+z/(b-z) == -1)
print(f'{count} exact assertions PASS')
