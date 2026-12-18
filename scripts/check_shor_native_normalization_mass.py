#!/usr/bin/env python3
"""Exact public finite algebra controls, not a kernel or cryptographic run."""
from itertools import product
from sympy import Poly, QQ, Symbol, cyclotomic_poly

z = Symbol('z')
checks = 0
for q in range(1, 9):
    p = Poly(cyclotomic_poly(q, z), z, domain=QQ)
    zero, one = (Poly(x, z, domain=QQ) for x in (0, 1))
    roots = [Poly(z**k, z, domain=QQ).rem(p) for k in range(q)]
    def bm(a, b): return (a*b).rem(p)
    def add(a, b): return (a[0]+b[0], a[1]+b[1])
    def mul(a, b):
        x, y = a
        u, v = b
        return (bm(x, u)+bm(y, v).mul_ground(QQ(1, q)), bm(x, v)+bm(y, u))
    def bs(a):
        return sum((roots[-k[0] % q].mul_ground(c) for k, c in a.terms()), zero)
    def star(a): return (bs(a[0]), bs(a[1]))
    O, I, alpha = (zero, zero), (one, zero), (zero, one)
    def fold(xs):
        out = O
        for x in xs: out = add(out, x)
        return out
    def dot(f, g): return fold(mul(star(x), y) for x, y in zip(f, g))
    def transform(t, sign):
        return [[fold(mul(alpha, mul((roots[sign*k*x % q], zero), t[x][j]))
                       for x in range(q)) for j in range(len(t[0]))] for k in range(q)]
    def gram(t):
        return [[dot([row[i] for row in t], [row[j] for row in t])
                 for j in range(len(t[0]))] for i in range(len(t[0]))]
    def mass(t): return fold(mul(star(x), x) for row in t for x in row)
    samples = [O, I, alpha, (roots[-1], one), (one, -one)]
    assert mul(alpha, alpha) == (one.mul_ground(QQ(1, q)), zero)
    checks += 1
    for a, b, c in product(samples, repeat=3):
        assert mul(mul(a, b), c) == mul(a, mul(b, c))
        assert mul(a, b) == mul(b, a)
        assert mul(a, add(b, c)) == add(mul(a, b), mul(a, c))
        assert star(mul(a, b)) == mul(star(a), star(b))
        checks += 4
    for width in (2, 3):
        uniform = [[alpha]+[O]*(width-1) for _ in range(q)]
        assert mass(uniform) == I
        checks += 1
        for table in (uniform, [[O]*width for _ in range(q)],
                      [[samples[(k+j)%len(samples)] for j in range(width)] for k in range(q)]):
            swapped = [row[:] for row in table]
            for k, row in enumerate(swapped):
                j = 1+k%(width-1)
                row[0], row[j] = row[j], row[0]
            fwd = transform(swapped, 1)
            assert transform(fwd, -1) == swapped
            assert gram(fwd) == gram(swapped)
            assert mass(fwd) == mass(swapped) == mass(table)
            assert any(x != O for row in fwd for x in row) == any(x != O for row in table for x in row)
            checks += 4
print(f'PASS {checks} exact assertions, dimensions 1..8, two target widths')
