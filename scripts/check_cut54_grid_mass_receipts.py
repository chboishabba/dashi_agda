#!/usr/bin/env python3
"""Independent public algebra and probability-law checks, not kernel execution."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random
from sympy import Poly, QQ, Symbol, cyclotomic_poly, divisors


def trim(a):
    i = 0
    while i < len(a) and a[i] == 0:
        i += 1
    return a[i:]


def interval_grid(cuts, lo, hi, eps, d):
    """Exact finite cell counts and independently computed event lengths."""
    n = len(cuts)-1
    counts = [0]*(n+1)
    lengths = [F(0)]*(n+1)
    checks = 0
    for k in range(d):
        a,b = F(k,d),F(k+1,d)
        out = next((i for i in range(n) if hi[i] <= a and b <= lo[i+1]),n)
        counts[out] += 1
        lengths[out] += b-a
        if out != n:
            assert cuts[out] <= a < b <= cuts[out+1]
        else:
            # Midpoint lies in an uncertainty strip of at least one cut.
            assert any(abs((a+b)/2-c) <= eps+F(1,d) for c in cuts)
        checks += 1
    assert sum(counts) == d
    assert all(F(c,d)==m for c,m in zip(counts,lengths))
    assert all(lengths[i] <= cuts[i+1]-cuts[i] for i in range(n))
    assert lengths[-1] <= 2*(n+1)*(eps+F(1,d))
    assert sum(cuts[i+1]-cuts[i]-lengths[i] for i in range(n)) == lengths[-1]
    return checks+5,counts[-1]


def main():
    rng = Random(54)
    x = Symbol('x')
    checks = recurrence = reflection = grids = refused = 0
    for n in range(1,65):
        p = Poly(cyclotomic_poly(n,x),x,domain=QQ)
        r = Poly(x**n-1,x,domain=QQ)
        ds = [int(d) for d in divisors(n) if d<n]
        rng.shuffle(ds)
        for d in ds:
            q = Poly(cyclotomic_poly(d,x),x,domain=QQ)
            r, rem = r.div(q)
            assert rem.is_zero and r.LC()==1
            checks += 1
        assert r == p
        recurrence += 1
        checks += 1
        for _ in range(12):
            a = Poly.from_list([F(rng.randrange(-8,9),5) for _ in range(n+2)],x,domain=QQ)
            b = a.rem(p)
            q = Poly.from_list([F(rng.randrange(-4,5),3) for _ in range(5)],x,domain=QQ)
            assert (b+p*q).rem(p)==b
            assert trim(b.all_coeffs())==trim((b+p*q).rem(p).all_coeffs())
            assert b.is_zero or b.degree() < p.degree()
            checks += 3
            reflection += 1
    for raw in product(range(4),repeat=3):
        total = sum(raw)
        if not total:
            continue
        c = [F(0)]
        for w in raw:
            c.append(c[-1]+w)
        true = [v/total for v in c]
        for precision in (2,4,6,8):
            err = F(1,2**precision)
            tl,tu = F(total)-err,F(total)+err
            l = [max(F(0),v-err)/tu for v in c]
            h = [(v+err)/tl for v in c]
            eps = max(u-v for v,u in zip(l,h))
            assert all(a<=t<=b for a,t,b in zip(l,true,h))
            assert all(t-a<=eps and b-t<=eps for a,t,b in zip(l,true,h))
            checks += 2
            for d in (4,16,64):
                k,r = interval_grid(true,l,h,eps,d)
                checks += k
                refused += r
                grids += 1
    # Public irrational boundary sqrt(2)/2, using exact squared tests.
    # Verify nesting and the rational enclosure, not a cryptographic state.
    for bits in range(1,33):
        d = 2**bits
        a = isqrt(d*d//2)
        l,h = F(a,d),F(a+1,d)
        assert 2*l*l < 1 < 2*h*h and h-l==F(1,d)
        checks += 1
    print(f'PASS {checks} assertions; {recurrence} factor recurrences; {reflection} reflection fixtures; {grids} normalized grids; {refused} refused cells; 32 irrational enclosure checks')


if __name__ == '__main__':
    main()
