#!/usr/bin/env python3
"""Exact finite operator congruence for the P.408 curl carrier.

The canonical finite map is the adjoint curl operator T = L^T.  With the
physical tangent metric H = I on the configured finite coordinate carrier,

    T^T H T = L L^T = C,

so m^T C^dagger m equals the physical tangent energy for m in im(L).
This is the actual finite operator construction already implicit in the KKT
carrier.  It does not assert that the interacting original Wilson transfer
has this T or this metric uniformly at every cutoff.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Penrose, DOI
10.1017/S0305004100030401. The finite matrix construction is a DASHI
reconstruction using the existing P.33 curl carrier.
"""

from itertools import product

import sympy as sp


N = 2
DIM = 4
COMPONENTS = 3
sites = list(product(range(N), repeat=DIM))
axes = range(DIM)
planes = [(i, j) for i in axes for j in axes if i < j]
links = [(site, axis) for site in sites for axis in axes]
faces = [(site, plane) for site in sites for plane in planes]
li = {key: i for i, key in enumerate(links)}
fi = {key: i for i, key in enumerate(faces)}


def shift(site, axis):
    out = list(site)
    out[axis] = (out[axis] + 1) % N
    return tuple(out)


L = sp.zeros(len(faces), len(links))
for site, (i, j) in faces:
    row = fi[(site, (i, j))]
    L[row, li[(shift(site, i), j)]] += 1
    L[row, li[(site, j)]] -= 1
    L[row, li[(shift(site, j), i)]] -= 1
    L[row, li[(site, i)]] += 1

T = L.T
H = sp.eye(L.cols)
C = L * L.T

assert T.T * H * T == C
assert T.T * T == C

# Run the same construction independently in each of the three su(2)
# components.  The block-diagonal physical operator is therefore the direct
# sum of three identical curl carriers, exactly matching the repository's
# LieCoordinate3 × positive-bond state carrier.
for component in range(COMPONENTS):
    u = sp.Matrix([3 * (i + component) - 5 for i in range(L.rows)])
    h = T * u
    m = L * h
    solution = next(iter(sp.linsolve((C, m))))
    free = set().union(*(value.free_symbols for value in solution))
    x = sp.Matrix(
        [value.subs({symbol: 0 for symbol in free}) for value in solution]
    )
    assert C * x == m
    assert (m.T * x)[0] == (h.T * H * h)[0]

# Negative control: a feature matrix with the wrong scale cannot be silently
# declared the same physical operator.
wrong = 2 * T
assert wrong.T * H * wrong != C

print("P408 finite operator congruence: PASS")
print(
    f"carrier: four-dimensional N={N}, components={COMPONENTS}, "
    f"L={L.rows}x{L.cols}, rank={L.rank()}"
)
print("constructed: T=L^T, H=I, T^T H T=C")
print("verified: m in im(L), m^T C^dagger m = h^T H h")
print("negative control: wrong-scale operator rejected")
print("OPEN: physical original-Wilson transfer must realize this T/H uniformly")
