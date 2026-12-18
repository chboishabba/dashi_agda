#!/usr/bin/env python3
"""Exact finite controls for the PF5 contact and CU7 exceptional transport.

DASHI extension of YMClayP408PerronFlux20261213.md §PF5 and
YMClayP408CoherentCurvature20261213.md §CU5 at d0e66dd7e.
These synthetic laws test the conditioning algebra only. No Wilson sampling,
uniform bound on actual failure rows or spectral gap is assumed here.
"""
from itertools import combinations, product

from sympy import Rational as Q


def group(law, length):
    blocks = {}
    for x, weight in law.items():
        blocks.setdefault(x[:length], {})[x] = weight
    return blocks


def mean(law, f):
    return sum(w * f(x) for x, w in law.items()) / sum(law.values())


def project(law, f, length):
    return {x: mean(block, f.__getitem__)
            for block in group(law, length).values() for x in block}


def details(law, f):
    n = len(next(iter(law)))
    p = [project(law, f, k) for k in range(n + 1)]
    return [{x: b[x] - a[x] for x in law} for a, b in zip(p, p[1:])]


def contact(law, mark, score):
    """Use genuinely independent conditional signs for the two noisy scores."""
    c = mean(law, lambda x: mark[x] ** 2)
    d = mean(law, lambda x: mark[x] * score[x])
    m = mean(law, lambda x: score[x] ** 2)
    assert c > 0 and mean(law, score.__getitem__) == mean(law, mark.__getitem__) == 0
    f = {x: score[x] - d * mark[x] / c for x in law}
    triple = {x + (a, b): w / 4 for x, w in law.items()
              for a, b in product((-1, 1), repeat=2)}
    left, right = [{z: f[z[:-2]] + z[i] * (2 + z[0]) for z in triple}
                   for i in (-2, -1)]
    u, v = details(triple, left), details(triple, right)
    for i, j in product(range(len(u)), repeat=2):
        measured = mean(triple, lambda z: u[i][z] * v[j][z])
        if i != j or i >= len(u) - 2:
            assert measured == 0
    energy = [mean(triple, lambda z: a[z] * b[z]) for a, b in zip(u, v)]
    assert all(e >= 0 for e in energy)
    assert c * sum(energy) == c * m - d * d
    return f, energy[:-2]


def coupling(left, right, shared):
    """Independent or common-uniform conditional completions on the same pair."""
    def intervals(block):
        t = Q(0)
        for x, w in block.items():
            s = t
            t += w / sum(block.values())
            yield x, s, t

    for (x, a, b), (y, c, d) in product(intervals(left), intervals(right)):
        mass = max(0, min(b, d) - max(a, c)) if shared else (b-a)*(d-c)
        if mass:
            yield x, y, mass


def level(law, f, k, risk, shared):
    """Reveal k coordinates, then forget the last one, as in CU7.

    risk(x,y) is the conditional failure probability after drawing completions.
    For a pair of retained labels the centered error is Cov(Delta,1_bad).
    Its variance bound uses only within-label oscillation of the witness.
    """
    fine, coarse = project(law, f, k), project(law, f, k-1)
    previous = mean(law, lambda x: (f[x]-fine[x])**2)
    detail = mean(law, lambda x: (fine[x]-coarse[x])**2)
    rows = {r: Q(0) for r in group(law, k)}
    damped = mixed = good = raw = centered = crude = Q(0)
    for block in group(law, k-1).values():
        b = sum(block.values())
        for (r, left), (s, right) in product(group(block, k).items(), repeat=2):
            l, h = sum(left.values()), sum(right.values())
            weight = l*h/b
            p = e = g = var = Q(0)
            delta = fine[next(iter(left))] - fine[next(iter(right))]
            for x, y, w in coupling(left, right, shared):
                prob = risk(x, y)
                assert 0 <= prob <= 1
                diff = f[x] - f[y]
                p += w*prob
                e += w*prob*diff
                g += w*(1-prob)*diff
                var += w*(diff-delta)**2
            cov = e - p*delta
            assert (1-p)*delta == g+cov and cov**2 <= p*(1-p)*var
            rows[r] += p*h/(2*b)
            rows[s] += p*l/(2*b)
            damped += weight*((1-p)*delta)**2
            mixed += weight*cov**2
            good += weight*g**2
            raw += weight*e**2
            centered += 2*weight*p*sum(mean(z, lambda x: (f[x]-coarse[x])**2)
                                      for z in (left, right))
            crude += 2*weight*p*sum(mean(z, lambda x: f[x]**2) for z in (left, right))

    rho = max(rows.values())
    assert raw <= centered <= 4*rho*(previous+detail)
    assert raw <= crude and mixed <= 4*rho*previous
    if rho < Q(1, 2):
        assert 2*(1-2*rho)**2*detail <= damped <= 2*(good+mixed)
        assert detail <= (good+4*rho*previous)/(1-2*rho)**2
    return rho, good, mixed, raw, centered, crude


def main():
    points = list(product((-1, 0, 1), repeat=3))
    uniform = dict.fromkeys(points, Q(1, 27))
    mark = {x: x[0] for x in points}
    score = {x: x[0]+x[0]*x[1]*x[2] for x in points}
    f, energy = contact(uniform, mark, score)
    assert energy == [0, 0, Q(8, 27)]
    for i, j in combinations(range(3), 2):
        for a, b in product((-1, 0, 1), repeat=2):
            assert sum(f[x] for x in points if (x[i], x[j]) == (a, b)) == 0

    tilted = {x: Q(4+x[0]*x[1]+x[2], 108) for x in points}
    other, _ = contact(tilted, mark, score)
    cases = 0
    for law, witness in ((uniform, f), (tilted, other)):
        for shared, scale in product((False, True), (4, 8, 16)):
            budget = Q(0)
            for k in (3, 2, 1):
                def risk(x, y):
                    return Q(int(x[-1] > y[-1]) + int(x[0] == 1), scale)
                rho, good, mixed, *_ = level(law, witness, k, risk, shared)
                assert rho < Q(1, 2)
                budget += (good+4*rho*budget)/(1-2*rho)**2
                cases += 1
            assert mean(law, lambda x: witness[x]**2) <= budget

    # A large shared coarse offset creates no exceptional difference.
    shifted = {x: f[x]+100*x[0] for x in points}
    for k in (2, 3):
        risk = lambda x, y: Q(int(x[2] > y[2]), 4)
        a, b = [level(uniform, v, k, risk, False) for v in (f, shifted)]
        assert a[:-1] == b[:-1] and b[-1] > 1000*b[-2]

    # Full failure on selected label pairs can be harmless. The row threshold
    # 1/2 is sharp if only row means are used, by a disconnected balanced cut.
    assert level(uniform, mark, 1, lambda x, y: Q(int(x[0] == -y[0])), True)[0] == Q(1, 3)
    binary = {(-1,): Q(1, 2), (1,): Q(1, 2)}
    rho, good, mixed, raw, *_ = level(binary, {x: x[0] for x in binary}, 1,
                                      lambda x, y: Q(int(x != y)), True)
    assert (rho, good, mixed, raw) == (Q(1, 2), 0, 0, 2)
    print(f"PASS: {cases} transport levels, mixed contacts, coarse shifts and sharp row cut")


if __name__ == "__main__":
    main()
