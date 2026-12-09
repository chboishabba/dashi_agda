#!/usr/bin/env python3
"""Independent exact reference checks of generic rational polynomial proofs.
No native proof-kernel execution or cryptographic task realization.
"""
from fractions import Fraction as F
from random import Random
from sympy import Poly, QQ, Symbol, cyclotomic_poly, divisors


def trim(xs):
    i = 0
    while i < len(xs) and xs[i] == 0:
        i += 1
    return xs[i:]


def evaluate(xs, x):
    v = F(0)
    for a in xs:
        v = v*x+a
    return v


def synthetic(xs, r):
    if not xs:
        return [], F(0)
    a = xs[0]
    q = []
    for b in xs[1:]:
        q.append(a)
        a = a*r+b
    return q, a


def add(a, b):
    n = max(len(a), len(b))
    return trim([x+y for x,y in zip([F(0)]*(n-len(a))+a,
                                    [F(0)]*(n-len(b))+b)])


def mul(a, b):
    out = []
    for i, x in enumerate(a):
        out = add(out, [x*y for y in b]+[F(0)]*(len(a)-1-i))
    return out


def divide(p, a):
    p, r = trim(p), trim(a)
    assert p and p[0] == 1
    q = []
    while r and len(r) >= len(p):
        k, a = len(r)-len(p), r[0]
        q = add(q, [a]+[F(0)]*k)
        nxt = add(r, [-a*x for x in p]+[F(0)]*k)
        assert len(nxt) < len(r)
        r = nxt
    return q, r


def main():
    rng = Random(55)
    checks = synthetic_cases = products = factors = 0
    for n in range(1,25):
        for _ in range(32):
            p = [F(rng.randrange(-7,8),rng.randrange(1,8)) for _ in range(n)]
            r = F(rng.randrange(-5,6),3)
            q, v = synthetic(p,r)
            assert len(q) == len(p)-1
            assert v == evaluate(p,r)
            if q:
                assert q[0] == p[0]
                checks += 1
            for x in (F(-2),F(-1,3),F(0),F(1,2),F(3),r):
                assert evaluate(p,x) == (x-r)*evaluate(q,x)+v
                checks += 1
            checks += 2
            synthetic_cases += 1
            a = trim(p)
            b = trim([F(rng.randrange(-5,6),5) for _ in range(1+n//2)])
            c = mul(a,b)
            if a and b:
                assert len(c) == len(a)+len(b)-1
                assert c[0] == a[0]*b[0]
                checks += 2
            else:
                assert c == []
                checks += 1
            for x in (F(-1),F(0),F(2,3)):
                assert evaluate(c,x) == evaluate(a,x)*evaluate(b,x)
                checks += 1
            products += 1
    x = Symbol('x')
    for n in range(1,65):
        ds = [int(d) for d in divisors(n) if d<n]
        rng.shuffle(ds)
        a = [F(1)]+[F(0)]*(n-1)+[F(-1)]
        for d in ds:
            p = [F(v) for v in Poly(cyclotomic_poly(d,x),x,domain=QQ).all_coeffs()]
            q,r = divide(p,a)
            assert not r and mul(p,q) == a and q[0] == 1
            checks += 3
            factors += 1
            a = q
        assert a == [F(v) for v in Poly(cyclotomic_poly(n,x),x,domain=QQ).all_coeffs()]
        checks += 1
    print(f'PASS {checks} assertions; {synthetic_cases} synthetic divisions; '
          f'{products} degree products; {factors} exact factor consumptions; 64 recurrence controls')


if __name__ == '__main__':
    main()
