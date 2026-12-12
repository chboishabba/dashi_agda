#!/usr/bin/env python3
"""Independent exact public algebra, enclosure and finite-permutation controls."""
from fractions import Fraction as F
from itertools import permutations, product
from math import isqrt
from random import Random
from sympy import Poly, QQ, Symbol, cyclotomic_poly


def scan(lower, upper, lo, hi):
    return next((i for i in range(len(lower)-1)
                 if upper[i] <= lo and hi <= lower[i+1]), None)


def check_grid(lower, upper, compare, eps, d):
    # compare(i,x) returns sign(x - exact cut i), without float arithmetic.
    n = len(lower)-1
    refused = 0
    checks = 0
    for k in range(d):
        lo, hi = F(k,d), F(k+1,d)
        out = scan(lower, upper, lo, hi)
        if out is not None:
            assert compare(out, lo) >= 0 and compare(out+1, hi) <= 0
            checks += 1
        else:
            refused += 1
            mid = (lo+hi)/2
            rad = eps + F(1,d)
            assert any(compare(i, mid-rad) <= 0 and compare(i, mid+rad) >= 0
                       for i in range(n+1))
            checks += 1
        # If both exact margins exceed the enclosure+cell uncertainty,
        # the midpoint cannot be refused or accepted into another event.
        rad = eps + F(1,d)
        mid = (lo+hi)/2
        for i in range(n):
            if compare(i, mid-rad) >= 0 and compare(i+1, mid+rad) <= 0:
                assert out == i
                checks += 1
    assert F(refused,d) <= 2*(n+1)*(eps+F(1,d))
    return checks+1, refused


def main():
    rng = Random(50)
    x = Symbol('x')
    checks = fixtures = 0
    for n in range(1,33):
        p = Poly(cyclotomic_poly(n,x),x,domain=QQ)
        def randpoly():
            return Poly.from_list([F(rng.randrange(-5,6),rng.randrange(1,6))
                                   for _ in range(n+3)], x, domain=QQ)
        for _ in range(10):
            b,d,q,s = (randpoly() for _ in range(4))
            a,c = b+p*q,d+p*s
            assert a+c == b+d+p*(q+s)
            assert a*c == b*d+p*(q*c+b*s)
            assert -a == -b+p*(-q)
            assert a.rem(p) == b.rem(p) and c.rem(p) == d.rem(p)
            assert (a*c).rem(p) == (a.rem(p)*c.rem(p)).rem(p)
            assert (a+c).rem(p) == (a.rem(p)+c.rem(p)).rem(p)
            checks += 6
            fixtures += 1
    grid_cases = refused_cells = 0
    for weights in product(range(3), repeat=3):
        if not sum(weights):
            continue
        cuts = [F(0)]
        for w in weights:
            cuts.append(cuts[-1]+F(w,sum(weights)))
        def cmp(i,v):
            return (v>cuts[i])-(v<cuts[i])
        for bits in range(1,8):
            d=2**bits
            eps=F(1,d)
            lower=[F(c*d//1,d) for c in cuts]
            upper=[min(F(1),l+eps) for l in lower]
            c,r=check_grid(lower,upper,cmp,eps,d)
            checks+=c
            refused_cells+=r
            grid_cases+=1
    # Irrational cut sqrt(2)/2 with a repeated (zero-mass) boundary.
    # Bounds use integer sqrt; exact comparisons square only nonnegative v.
    def cmp_irr(i,v):
        if i==0:
            return (v>0)-(v<0)
        if i==3:
            return (v>1)-(v<1)
        if v<0:
            return -1
        z=2*v*v-F(1)
        return (z>0)-(z<0)
    for bits in range(1,13):
        d=2**bits
        for precision in (bits,bits+3):
            den=2**precision
            a=isqrt(den*den//2)
            l,h=F(a,den),F(a+1,den)
            assert 2*l*l<1<2*h*h
            checks+=1
            c,r=check_grid([F(0),l,l,F(1)],[F(0),h,h,F(1)],cmp_irr,F(1,den),d)
            checks+=c
            refused_cells+=r
            grid_cases+=1
    # Independent generic permutations: every permutation in sizes 1..6.
    # Construct coordinate swaps by sorting desired labels into place.
    permutation_cases=0
    for n in range(1,7):
        for p in permutations(range(n)):
            labels=list(range(n))
            swaps=[]
            for i,desired in enumerate(p):
                j=labels.index(desired)
                if i!=j:
                    labels[i],labels[j]=labels[j],labels[i]
                    swaps.append((i,j))
            assert tuple(labels)==p
            original=[F(rng.randrange(-9,10),7) for _ in range(n)]
            out=original[:]
            for i,j in swaps:
                out[i],out[j]=out[j],out[i]
            assert out==[original[j] for j in p]
            for i,j in reversed(swaps):
                out[i],out[j]=out[j],out[i]
            assert out==original
            checks+=3
            permutation_cases+=1
    print(f'PASS {checks} assertions; {fixtures} polynomial witness fixtures; '
          f'{grid_cases} certified grids; {refused_cells} refused cells; '
          f'{permutation_cases} generic permutation traces')


if __name__ == '__main__':
    main()
