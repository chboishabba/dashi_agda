#!/usr/bin/env python3
"""Independent exact checks for dense polynomial representation and divisor lists."""
from fractions import Fraction as F
from random import Random
from sympy import Poly, QQ, Symbol, cyclotomic_poly, divisors


def dense(p, n):
    return [F(p.nth(k)) for k in range(n-1, -1, -1)]


def encode(xs, x):
    p = Poly(0, x, domain=QQ)
    for a in xs:
        p = p * Poly(x, x, domain=QQ) + Poly(a, x, domain=QQ)
    return p


def selected(n, k):
    return [d for d in range(k, 0, -1) if n % d == 0]


def main():
    rng = Random(56)
    x = Symbol('x')
    checks = truncations = selections = families = 0
    for degree in range(21):
        for _ in range(10):
            p = Poly.from_list([F(rng.randrange(-8,9), rng.randrange(1,8)) for _ in range(degree+1)], x, domain=QQ)
            for n in (0, 1, degree//2, degree+1, degree+3):
                a = dense(p,n)
                q = encode(a,x)
                assert len(a) == n
                for k in range(degree+4):
                    assert q.nth(k) == (p.nth(k) if k<n else 0)
                    checks += 1
                if n>degree:
                    assert q == p
                    checks += 1
                checks += 1
                truncations += 1
    for n in range(1,97):
        for k in (0,n//2,n-1,n,n+2):
            ds = selected(n,k)
            assert len(ds) == len(set(ds)) and ds == sorted(ds, reverse=True)
            assert set(ds) == {int(d) for d in divisors(n) if d<=k}
            checks += 2
            selections += 1
        p = Poly(cyclotomic_poly(n,x), x, domain=QQ)
        tail = dense(p, int(p.degree()))
        assert encode([F(1)]+tail,x) == p
        prior = Poly(1,x,domain=QQ)
        for d in selected(n,n-1):
            prior *= Poly(cyclotomic_poly(d,x), x, domain=QQ)
        assert prior * p == Poly(x**n-1,x,domain=QQ)
        for a in (F(-2), F(0), F(1,3), F(2)):
            assert a**n-1 == prior.eval(a)*p.eval(a)
            checks += 1
        checks += 2
        families += 1
    print(f'PASS {checks} assertions; {truncations} dense truncations; {selections} descending divisor selections; {families} monic family identities')


if __name__ == '__main__':
    main()
