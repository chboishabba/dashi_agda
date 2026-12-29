#!/usr/bin/env python3
"""Exact finite mixture/conditioning controls, not a Wilson spectral computation."""
from fractions import Fraction as Q
from random import Random

rng = Random(369412)
checks = 0


def check(test):
    global checks
    assert test
    checks += 1


for k in range(1, 501):
    # First-contact excited mass: 1/1024 <= D <= 1/500.
    D = Q(1, 1024) + Q(k, 500) * (Q(1, 500) - Q(1, 1024))
    w = D / (1 + D)
    check(1 / w <= 1025)
    check(1 / (1 - w) <= Q(501, 500))
    check(1 / (w * (1 - w)) <= 1027)
    n = 7
    a = [rng.randrange(1, 100) for _ in range(n)]
    b = [rng.randrange(1, 100) for _ in range(n)]
    vac = [Q(x, sum(a)) for x in a]
    exc = [Q(x, sum(b)) for x in b]
    mu = [(1 - w) * x + w * y for x, y in zip(vac, exc)]
    # One common Markov kernel of remaining history given the slice.
    good = [Q(rng.randrange(1, 101), 100) for _ in range(n)]
    xp = [Q(rng.randrange(-100, 101), 100) for _ in range(n)]
    eps = sum(p * (1 - g) for p, g in zip(mu, good))
    posterior = [w * y / p for y, p in zip(exc, mu)]
    check(all(0 <= u <= 1 for u in posterior))
    check(sum(p * u for p, u in zip(mu, posterior)) == w)
    check(all(y <= 1025 * p for y, p in zip(exc, mu)))
    check(all(x <= Q(501, 500) * p for x, p in zip(vac, mu)))
    def mean(p, x):
        return sum(t * u for t, u in zip(p, x))
    def conditioned(p):
        z = mean(p, good)
        return [t * g / z for t, g in zip(p, good)]
    diff = mean(exc, xp) - mean(vac, xp)
    diff_g = mean(conditioned(exc), xp) - mean(conditioned(vac), xp)
    check(abs(diff - diff_g) <= 2054 * eps)
    cov = mean(mu, [u * x for u, x in zip(posterior, xp)]) - w * mean(mu, xp)
    check(cov == w * (1 - w) * diff)
    check(abs(diff - sum((y - x) * g * t for x, y, g, t in zip(vac, exc, good, xp))) <= 1027 * eps)
    check(mean(exc, [1 - g for g in good]) <= 1025 * eps)
    check(mean(vac, [1 - g for g in good]) <= Q(501, 500) * eps)

print(f'{checks} exact assertions PASS')
