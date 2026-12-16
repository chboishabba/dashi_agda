#!/usr/bin/env python3
"""Finite deterministic disclosure tests for DASHI recursive witnesses.
Trusted fixture only: no actual permission, cryptography or QEF source binding.
"""
from fractions import Fraction
from itertools import product
from hashlib import sha256


def collision(policy, observer):
    seen = {}
    for i, (p, o) in enumerate(zip(policy, observer, strict=True)):
        if p in seen and seen[p][1] != o:
            return seen[p][0], i
        seen[p] = (i, o)
    return None


def sufficient(policy, observer):
    return collision(policy, observer) is None


def partitions(n):
    def go(prefix):
        if len(prefix) == n:
            yield prefix
        else:
            for k in range(max(prefix, default=-1) + 2):
                yield from go(prefix + (k,))
    return list(go(()))


def replay(seed, rules):
    path = [seed]
    for _ in range(16):
        candidates = [Fraction(path[-1] * a, b) for a, b in rules]
        next_value = next((v.numerator for v in candidates if v.denominator == 1), None)
        if next_value is None:
            return tuple(path)
        path.append(next_value)
    raise AssertionError('fixture did not terminate')


def phase(n):
    v = 0
    for p in (2, 3, 5):
        while n % p == 0:
            n //= p
            v += 1
    return v % 3


def response(policy, demand, grants, checks, actual):
    """Trusted finite broker. Policy/grant/check inventories are fixture inputs.
    A globally disallowed plan returns one constant result, never a witness-
    dependent explanation. Entire optional-response observation is checked.
    """
    if not sufficient(policy, demand):
        return ('unavailable',)
    views = tuple(('answer', d) if g and c else ('unavailable',)
                  for d, g, c in zip(demand, grants, checks, strict=True))
    if not sufficient(policy, views):
        return ('unavailable',)
    return views[actual]


def main():
    parts = partitions(4)
    count = 0
    for p, d in product(parts, repeat=2):
        possible = [v for v in parts if sufficient(p, v) and sufficient(v, d)]
        assert bool(possible) == sufficient(p, d)
        if possible:
            assert d in possible and all(sufficient(v, d) for v in possible)
        else:
            i, j = collision(p, d)
            assert p[i] == p[j] and d[i] != d[j]
        count += len(parts)
    # Entire same-policy joint transcript, including adaptive choice.
    joints = adaptive = 0
    for p, a, b in product(parts, repeat=3):
        pair = tuple(zip(a, b))
        assert sufficient(p, pair) == (sufficient(p, a) and sufficient(p, b))
        joints += 1
        if sufficient(p, a) and sufficient(p, b):
            alt = tuple((a[i], b[i] if a[i] % 2 else p[i]) for i in range(4))
            assert sufficient(p, alt)
            adaptive += 1
    # Distinct original return histories, exact ordered FRACTRAN replay.
    a = replay(196883, ((5, 71), (3, 59), (2, 47)))
    b = replay(196883, ((2, 47), (3, 59), (5, 71)))
    assert a == (196883, 13865, 705, 30)
    assert b == (196883, 8378, 426, 30)
    paths = (a, b)
    wave = tuple(tuple(map(phase, path)) for path in paths)
    assert wave[0] == wave[1]
    public = tuple((path[-1], w) for path, w in zip(paths, wave))
    assert sufficient(public, (30, 30)) and not sufficient(public, paths)
    assert not sufficient(public, tuple(sha256(repr(path).encode()).hexdigest() for path in paths))
    # A hidden result may be identifiable only from combined observations.
    worlds = tuple(product(range(3), repeat=2))
    secret = tuple(x for x, r in worlds)
    mask = tuple(r for x, r in worlds)
    masked = tuple((x + r) % 3 for x, r in worlds)
    assert not sufficient(mask, secret) and not sufficient(masked, secret)
    assert sufficient(tuple(zip(mask, masked)), secret)
    # One selected joint policy permits only the masked value, not the mask.
    assert not sufficient(masked, tuple(zip(masked, mask)))
    # Exhaustive actual permission / check / response controls.
    gates = 0
    for p, d in product(parts, repeat=2):
        for grants, checks in product(product((False, True), repeat=4), repeat=2):
            raw = tuple(('answer', v) if g and c else ('unavailable',)
                        for v, g, c in zip(d, grants, checks))
            allowed = sufficient(p, d) and sufficient(p, raw)
            got = tuple(response(p, d, grants, checks, i) for i in range(4))
            assert sufficient(p, got)
            assert got == (raw if allowed else (('unavailable',),) * 4)
            assert all(g and c and v == ('answer', d[i])
                       for i, (g, c, v) in enumerate(zip(grants, checks, got)) if v[0] == 'answer')
            gates += 1
    # Uniform authorized response vs status channel.
    assert response(public, (30, 30), (True, True), (True, True), 0) == ('answer', 30)
    assert response(public, (30, 30), (True, False), (True, True), 0) == ('unavailable',)
    assert response(public, paths, (True, True), (True, True), 0) == ('unavailable',)
    print(f'PASS {count} candidate plans; {joints} joint policies; {adaptive} adaptive transcripts; {gates} grant/check inventories; arithmetic and cumulative-leakage controls')


if __name__ == '__main__':
    main()
