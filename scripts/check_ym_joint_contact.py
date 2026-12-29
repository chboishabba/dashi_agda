"""Exact three-slice checks for TG106 PF5, YMClayP408PerronFlux20261213.md.

DASHI extension of the conditional-product calculation at d0e66dd7e.
This finite reversible three-site control tests the contact identity only.
It does not implement Wilson dynamics or assume independent spatial sites.
"""
from itertools import product

import sympy as sp


def split_identity():
    """Unrestricted complex contacts with positive component variances."""
    c, k = sp.symbols("c k", positive=True)
    m, n, a, b, r, t = sp.symbols("m n a b r t", real=True)
    d, e = a+sp.I*b, r+sp.I*t
    det = (c+k)*(m+n)-abs(d+e)**2
    within = (c+k)*(m-abs(d)**2/c+n-abs(e)**2/k)
    mismatch = c*k*abs(d/c-e/k)**2
    assert sp.cancel(det-within-mismatch) == 0


def contact():
    # At fixed x let L = Y - 2 A, g = E[L|x], eta = L - g.
    # Check every matrix entry, allowing different scores on left and right.
    g, h, e, f = sp.symbols("g h e f", real=True)
    terms = [g*h, e*h, g*f, e*f]
    assert sp.expand((g+e)*(h+f)-sum(terms)) == 0
    # Cross-row independence kills e*f. Sharing a row would bias M by 4F.
    states = list(product((-1, 1), repeat=3))
    sites = range(3)
    def spatial(x):
        return 5 + sum(x[i]*x[i-1] for i in sites)

    def bond(x, y):
        return spatial(x)*sp.prod(2+x[i]*y[i] for i in sites)*spatial(y)

    mass = {x: sum(bond(x, y) for y in states) for x in states}
    pi = {x: sp.Rational(mass[x], sum(mass.values())) for x in states}
    assert sum(pi[x]*x[0]*x[1] for x in states) > 0
    marks, scores = {}, {}
    zero = sp.zeros(3)
    fisher, cross, shared = zero, zero, zero
    for x in states:
        p = {y: sp.Rational(bond(x, y), mass[x]) for y in states}
        marks[x] = sp.Matrix(x)
        # Include an even, centered two-site component in every spatial mode.
        pair = sum(pi[t]*t[0]*t[1] for t in states)
        bare = sp.Matrix([4*x[i]+x[i]*x[i-1]-pair+x[i-1]*x[i]*x[(i+1)%3] for i in sites])
        a = {y: sp.Matrix([y[i]+x[i]*y[i-1]*y[(i+1)%3] for i in sites])
             for y in states}
        mean = sum((p[y]*a[y] for y in states), sp.zeros(3, 1))
        G = scores[x] = bare-2*mean
        L = {y: bare-2*a[y] for y in states}
        eta = {y: L[y]-G for y in states}
        F = sum((p[y]*(a[y]-mean)*(a[y]-mean).T for y in states), zero)
        fisher += pi[x]*F
        shared += pi[x]*sum((p[y]*L[y]*L[y].T for y in states), zero)

        # Integrate the literal pair before using any cancellation.
        parts = [zero]*4
        mixed_square = 0
        for y, z in product(states, repeat=2):
            w = p[y]*p[z]
            mix = eta[y]*eta[z].T
            pieces = [G*G.T, eta[y]*G.T, G*eta[z].T, mix]
            assert sum(pieces, zero) == L[y]*L[z].T
            parts = [old+w*new for old, new in zip(parts, pieces)]
            mixed_square += w*sum(t*t for t in mix)
            cross += pi[x]*w*L[y]*L[z].T
        assert parts == [G*G.T, zero, zero, zero]
        assert mixed_square == 16*F.trace()**2 > 0

    assert shared-cross == 4*fisher and fisher[0, 1] != 0
    for family in (marks, scores):
        assert sum((pi[x]*family[x] for x in states), sp.zeros(3, 1)).is_zero_matrix
    assert cross == sum((pi[x]*scores[x]*scores[x].T for x in states), zero)
    return pi, marks, scores


def separator(pi, marks, scores, mode, key):
    # Test both zero momentum and a nontrivial C3 character. No division
    # by a vanishing projected mark when the separator is blind to it.
    def gram(x, g):
        return sum((sp.expand(pi[s]*x[s].conjugate()*g[s]) for s in pi))

    def split(family):
        a = {s: sp.expand(mode.dot(family[s])) for s in pi}
        groups = {key(s): [t for t in pi if key(t) == key(s)] for s in pi}
        coarse = {k: sp.expand(sum(pi[t]*a[t] for t in ts)/sum(pi[t] for t in ts))
                  for k, ts in groups.items()}
        b = {s: coarse[key(s)] for s in pi}
        return a, b, {s: sp.expand(a[s]-b[s]) for s in pi}

    X, G = split(marks), split(scores)
    for u, v in product((X, G), repeat=2):
        assert gram(u[1], v[2]) == 0
    C, M, D = ([gram(x, y) for x, y in zip(u, v)]
               for u, v in ((X, X), (G, G), (X, G)))
    for total, low, high in (C, M, D):
        assert total == low + high
    assert C[0] > 0 and M[0] > 0
    det = C[0]*M[0]-abs(D[0])**2
    slope = D[0]/C[0]
    residual = [{s: sp.expand(g[s]-slope*x[s]) for s in pi} for x, g in zip(X, G)]
    assert gram(X[0], residual[0]) == 0
    assert det == C[0]*sum(gram(r, r) for r in residual[1:]) > 0
    if C[1]*C[2]:
        internal = sum(C[0]*(M[i]-abs(D[i])**2/C[i]) for i in (1, 2))
        mismatch = C[1]*C[2]*abs(D[1]/C[1]-D[2]/C[2])**2
        assert det == internal + mismatch
        return mismatch
    return None


if __name__ == "__main__":
    split_identity()
    law = contact()
    omega = (-1+sp.I*sp.sqrt(3))/2
    for k in range(3):
        v = sp.Matrix([sp.expand(omega**(i*k)) for i in range(3)])
        assert separator(*law, v, lambda s: s == (1, 1, -1)) > 0
        assert separator(*law, v, lambda s: 0) is None
        assert separator(*law, v, lambda s: s) is None
    print("PASS: 512 triples, 3 modes, 3 separators, shared-row bias and mixed variance")
