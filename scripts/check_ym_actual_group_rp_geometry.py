#!/usr/bin/env python3
"""Exact finite geometry and character-kernel regressions, not continuum acceptance."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def step(x, a, s, L):
    return tuple((t + s * (i == a)) % L for i, t in enumerate(x))


def face(x, a, b, L):
    return ((x, a, 1), (step(x, a, 1, L), b, 1),
            (step(x, b, 1, L), a, -1), (x, b, -1))


def reflect_site(x, k, L):
    return ((k - x[0]) % L,) + x[1:]


def reflect_bond(e, k, L):
    x, a, s = e
    y = reflect_site(x, k, L)
    return (step(y, 0, -1, L), a, -s) if a == 0 else (y, a, s)


def cycles(w):
    rev = tuple((x, a, -s) for x, a, s in reversed(w))
    return [z[i:] + z[:i] for z in (w, rev) for i in range(len(z))]


def side(e, L, link):
    x, a, _ = e
    t, m = x[0], L // 2
    if link:
        if a == 0 and t in (m - 1, L - 1):
            return 0
        return 1 if t < m else -1
    if a != 0 and t in (0, m):
        return 0
    return 1 if (t < m if a == 0 else 0 < t < m) else -1


def geometry(L, link):
    assert L >= 4 and L % 2 == 0
    k = L - 1 if link else 0
    counts = Counter()
    checks = 0
    for x in product(range(L), repeat=4):
        for a in range(4):
            e = (x, a, 1)
            re = reflect_bond(e, k, L)
            assert reflect_bond(re, k, L) == e
            assert side(re, L, link) == -side(e, L, link)
            checks += 2
        for a, b in combinations(range(4), 2):
            w = face(x, a, b, L)
            rw = tuple(reflect_bond(e, k, L) for e in w)
            y = reflect_site(x, k, L)
            if a == 0:
                y = step(y, 0, -1, L)
            assert rw in cycles(face(y, a, b, L))
            checks += 1
            signs = [side(e, L, link) for e in w]
            if 1 in signs and -1 in signs:
                assert link and a == 0 and signs.count(0) == 2
                plus = w[signs.index(1)]
                minus = w[signs.index(-1)]
                rplus = reflect_bond(plus, k, L)
                assert rplus[:2] == minus[:2] and rplus[2] == -minus[2]
                counts['cross'] += 1
                checks += 2
            elif all(s == 0 for s in signs):
                assert not link and a != 0
                counts['boundary'] += 1
                checks += 1
            else:
                counts['plus' if 1 in signs else 'minus'] += 1
    assert counts['plus'] == counts['minus']
    assert counts['cross' if link else 'boundary'] == 6 * L**3
    assert counts.total() == 6 * L**4
    return checks + 3, dict(counts)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def gram_checks():
    # Rational unit quaternions: the normalized real trace of SU(2)
    # U(q) U(p)^dagger is q dot p. Also valid as a real feature kernel.
    points = [(Q(1), Q(0), Q(0), Q(0)), (Q(0), Q(1), Q(0), Q(0)),
              (Q(-1), Q(0), Q(0), Q(0)), (Q(3, 5), Q(4, 5), Q(0), Q(0)),
              (Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 2))]
    checks = 0
    for x in points:
        assert dot(x, x) == 1
        checks += 1
    coeffs = [(Q(1), Q(2)), (Q(-3), Q(1, 2)), (Q(2), Q(-4)),
              (Q(0), Q(1)), (Q(3, 7), Q(-2, 7))]
    for k in range(5):
        pair = sum(dot(x, y)**k * dot(c, d)
                   for x, c in zip(points, coeffs) for y, d in zip(points, coeffs))
        square = Q(0)
        for word in product(range(4), repeat=k):
            amp = [Q(0), Q(0)]
            for x, c in zip(points, coeffs):
                feature = Q(1)
                for i in word:
                    feature *= x[i]
                for j in range(2):
                    amp[j] += feature * c[j]
            square += dot(amp, amp)
        assert pair == square and square >= 0
        checks += 2
    for beta in (Q(0), Q(1, 8), Q(1), Q(12)):
        for degree in range(5):
            pair = sum(sum((beta * dot(x, y))**k / factorial(k)
                           for k in range(degree + 1)) * dot(c, d)
                       for x, c in zip(points, coeffs) for y, d in zip(points, coeffs))
            assert pair >= 0
            checks += 1
    # An adjoint-only character cannot distinguish the two SU(2) central
    # elements: its real 3x3 rotation is the same identity at q and -q.
    assert points[0] != points[2] and tuple(-a for a in points[0]) == points[2]
    return checks + 1


if __name__ == '__main__':
    total = 0
    for L in (4, 6, 8, 10):
        for link in (False, True):
            checks, counts = geometry(L, link)
            total += checks
            print(L, 'link' if link else 'site', checks, counts, flush=True)
    gram = gram_checks()
    print('character kernel checks', gram, flush=True)
    print('PASS', total + gram, 'counted exact checks', flush=True)
