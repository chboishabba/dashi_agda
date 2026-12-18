#!/usr/bin/env python3
"""Exact public dyadic root tower vs signed-wrap polynomial arithmetic.
Donor: scripts/check_ym_dyadic_cyclotomic_full_20261117.py.
No kernel acceptance or operational cryptographic execution.
"""
from fractions import Fraction as F
from random import Random
from functools import lru_cache


def scalar(n, x):
    return (F(x),) + (F(0),) * ((1 << n) - 1)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(a, s):
    return tuple(s * x for x in a)


@lru_cache(None)
def root(n):
    if n == 0:
        return scalar(0, -1)
    return (F(0), F(1)) + (F(0),) * ((1 << n) - 2)


def mul(n, a, b):
    if n == 0:
        return (a[0] * b[0],)
    x, y = a[::2], a[1::2]
    u, v = b[::2], b[1::2]
    low = add(mul(n-1, x, u), mul(n-1, root(n-1), mul(n-1, y, v)))
    high = add(mul(n-1, x, v), mul(n-1, y, u))
    return tuple(t for pair in zip(low, high) for t in pair)


def signed_wrap(a, b):
    m = len(a)
    out = [F(0)] * m
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            q, r = divmod(i+j, m)
            out[r] += (-1 if q else 1) * x * y
    return tuple(out)


def monomial(n, d):
    m = 1 << n
    q, r = divmod(d, m)
    out = [F(0)] * m
    out[r] = F(-1 if q % 2 else 1)
    return tuple(out)


def half_hit(n, d):
    assert 0 < d < 2 << n
    if d % 2:
        return 1 << n
    return half_hit(n-1, d//2)


def power(n, a, k):
    out = scalar(n, 1)
    while k:
        if k % 2:
            out = mul(n, out, a)
        k //= 2
        if k:
            a = mul(n, a, a)
    return out


def main():
    rng = Random(45)
    checks = witnesses = matrix_pairs = 0
    beta = F(1)
    for n in range(5):
        m, q = 1 << n, 2 << n
        one, neg, zero = (scalar(n, x) for x in (1, -1, 0))
        beta /= 2
        assert scale(one, beta * q) == one
        checks += 1
        assert power(n, root(n), m) == neg
        assert power(n, root(n), q) == one
        checks += 2
        for i in range(q):
            for j in range(q):
                assert mul(n, monomial(n, i), monomial(n, j)) == monomial(n, i+j)
                checks += 1
        for d in range(1, q):
            h = half_hit(n, d)
            r = monomial(n, d)
            assert power(n, r, h) == neg
            s = zero
            for k in range(h):
                s = add(s, monomial(n, d*k))
            w = scale(s, F(-1, 2))
            assert mul(n, w, r) == add(w, one)
            assert power(n, r, q) == one
            checks += 3
            witnesses += 1
        for _ in range(12):
            a, b = (tuple(F(rng.randint(-3, 3), rng.randint(1, 4)) for _ in range(m)) for _ in range(2))
            assert mul(n, a, b) == signed_wrap(a, b)
            checks += 1
        for i in range(q):
            for j in range(q):
                d = (j-i) % q
                left = zero
                right = zero
                for k in range(q):
                    l = monomial(n, (q-i)*k + j*k)
                    r = monomial(n, k*i + (q-k)*j)
                    assert l == monomial(n, d*k)
                    assert r == monomial(n, -d*k)
                    left = add(left, l)
                    right = add(right, r)
                    checks += 2
                expected = one if i == j else zero
                assert scale(left, beta) == expected
                assert scale(right, beta) == expected
                checks += 2
                matrix_pairs += 1
        print(f'depth={n} order={q} witnesses={q-1}', flush=True)
    print(f'PASS {checks} exact assertions; {witnesses} difference witnesses; {matrix_pairs} ordered matrix pairs; Q=2..32')


if __name__ == '__main__':
    main()
