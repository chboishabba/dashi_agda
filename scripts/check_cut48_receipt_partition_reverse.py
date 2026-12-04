#!/usr/bin/env python3
"""Independent exact public math controls for Cut48, not a kernel receipt."""
from fractions import Fraction as F
from itertools import product
from random import Random
from sympy import Poly, QQ, Symbol, cyclotomic_poly


def divides(d, n):
    if d == 0:
        return False
    fuel = n + 1
    while n and fuel:
        if d > n:
            return False
        n -= d
        fuel -= 1
    return n == 0


def cut(ws, i):
    return sum(ws[:i], F(0))


def choose(ws, u):
    for i, w in enumerate(ws):
        if u < 0:
            return None
        if u < w:
            return i
        u -= w
    return None


def act(table, i, j, gate):
    a, b, c, d = gate
    out = [r[:] for r in table]
    out[i] = [a*x+b*y for x, y in zip(table[i], table[j])]
    out[j] = [c*x+d*y for x, y in zip(table[i], table[j])]
    return out


def main():
    checks = 0
    rng = Random(48)
    x = Symbol('x')
    polys = {n: Poly(cyclotomic_poly(n, x), x, domain=QQ) for n in range(1, 41)}
    for n in polys:
        ds = [d for d in range(1, n) if divides(d, n)]
        assert ds == [d for d in range(1, n) if n % d == 0]
        checks += n
        p = Poly(1, x, domain=QQ)
        for d in ds:
            p *= polys[d]
        assert p * polys[n] == Poly(x**n-1, x, domain=QQ)
        checks += 1
        for _ in range(4):
            a = Poly.from_list([F(rng.randrange(-3, 4), 3) for _ in range(n+2)], x, domain=QQ)
            q, r = a.div(polys[n])
            assert q*polys[n]+r == a
            assert r.is_zero or r.degree() < polys[n].degree()
            b = Poly(x+2, x, domain=QQ)
            assert (a*b).rem(polys[n]) == (a.rem(polys[n])*b.rem(polys[n])).rem(polys[n])
            checks += 3
    partitions = 0
    for w in product(range(4), repeat=4):
        if not sum(w):
            continue
        ws = [F(v, sum(w)) for v in w]
        samples = sorted(set([F(k, 32) for k in range(-1, 34)] + [cut(ws, i) for i in range(5)]))
        for u in samples:
            obs = choose(ws, u)
            expected = [i for i in range(4) if cut(ws, i) <= u < cut(ws, i+1)]
            assert len(expected) <= 1
            assert obs == (expected[0] if expected else None)
            assert (obs is None) == (u < 0 or u >= 1)
            checks += 3
        partitions += 1
    traces = 0
    gate = (F(3,5), F(4,5), F(-4,5), F(3,5))
    adj = (gate[0], gate[2], gate[1], gate[3])
    for n in range(2, 9):
        for width in (1, 3):
            for g in range(9):
                original = [[F(rng.randrange(-4, 5)) for _ in range(width)] for _ in range(n)]
                trace = [tuple(rng.sample(range(n), 2)) for _ in range(g)]
                t = original
                for i,j in trace:
                    t = act(t,i,j,gate)
                for i,j in reversed(trace):
                    t = act(t,i,j,adj)
                assert t == original
                assert len(list(reversed(trace))) == g
                checks += 2
                traces += 1
    print(f'PASS {checks} exact assertions; 40 orders; {partitions} partitions; {traces} reverse traces')


if __name__ == '__main__':
    main()
