#!/usr/bin/env python3
"""Independent public polynomial and joint-coordinate mathematical checks."""
from fractions import Fraction as F
from random import Random
from sympy import Poly, QQ, Symbol, cyclotomic_poly


def trim(xs):
    i = 0
    while i < len(xs) and xs[i] == 0:
        i += 1
    return xs[i:]


def encode(xs, x):
    return Poly.from_list(xs or [0], x, domain=QQ)


def coefficients(p):
    return trim([F(c) for c in p.all_coeffs()])


def main():
    rng = Random(49)
    x = Symbol('x')
    checks = divisions = traces = 0
    for n in range(1, 41):
        p = Poly(cyclotomic_poly(n, x), x, domain=QQ)
        for _ in range(12):
            a = [F(rng.randrange(-4, 5), 3) for _ in range(n + 2)]
            q, r = encode(a, x).div(p)
            qs, rs = coefficients(q), coefficients(r)
            assert trim(qs) == qs and trim(rs) == rs
            assert len(rs) < len(coefficients(p))
            assert encode(qs, x) * p + encode(rs, x) == encode(a, x)
            assert coefficients(encode(qs, x)) == qs
            assert coefficients(encode(rs, x)) == rs
            checks += 5
            divisions += 1
    for q in range(1, 7):
        for w in range(1, 6):
            table = [[F(rng.randrange(-5, 6)) for _ in range(w)] for _ in range(q)]
            flat = [v for row in table for v in row]
            assert [flat[i*w:(i+1)*w] for i in range(q)] == table
            checks += 1
            for i in range(q):
                for k in range(w):
                    assert divmod(i*w+k, w) == (i,k)
                    checks += 1
            if len(flat) < 2:
                continue
            for _ in range(8):
                a,b = rng.sample(range(len(flat)), 2)
                f = flat[:]
                u,v = f[a],f[b]
                f[a],f[b] = F(3,5)*u+F(4,5)*v, -F(4,5)*u+F(3,5)*v
                assert sum(t*t for t in f) == sum(t*t for t in flat)
                u,v = f[a],f[b]
                f[a],f[b] = F(3,5)*u-F(4,5)*v, F(4,5)*u+F(3,5)*v
                assert f == flat
                checks += 2
                traces += 1
            if w > 1:
                clean = [[F(1) if k == 0 else F(0) for k in range(w)] for _ in range(q)]
                f = [v for row in clean for v in row]
                f[0], f[1] = f[1], f[0]
                assert all(row[1] == 0 for row in clean)
                assert f[1] != 0
                checks += 2
    print(f'PASS {checks} assertions; {divisions} monic divisions; {traces} joint-coordinate reverse fixtures')


if __name__ == '__main__':
    main()
