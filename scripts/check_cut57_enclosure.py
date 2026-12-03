#!/usr/bin/env python3
"""Independent rational enclosure controls; not a kernel test."""
from fractions import Fraction as F
from random import Random


def point(x):
    return F(x), F(0)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def neg(a):
    return -a[0], a[1]


def mul(a, b):
    c,r = a
    d,s = b
    return c*d, abs(c)*s+abs(d)*r+r*s


def contains(a, x):
    return abs(x-a[0]) <= a[1]


def cmul(a,b):
    return add(mul(a[0],b[0]),neg(mul(a[1],b[1]))), add(mul(a[0],b[1]),mul(a[1],b[0]))


def cadd(a,b):
    return add(a[0],b[0]),add(a[1],b[1])


def const(q):
    return point(q),point(0)


def evaluate(a,p):
    v = const(0)
    for q in p:
        v = cadd(cmul(v,a),const(q))
    return v


def mass(a):
    return add(mul(a[0],a[0]),mul(a[1],a[1]))


def main():
    rng = Random(57)
    checks = cases = cuts = roots = 0
    for _ in range(480):
        z = tuple(F(rng.randrange(-8,9),7) for _ in range(2))
        radii = tuple(F(rng.randrange(1,9),128) for _ in range(2))
        a = tuple((x+r*F(rng.randrange(-4,5),4),r) for x,r in zip(z,radii))
        alpha = F(rng.randrange(1,9),9)
        b = (alpha+F(1,128),F(1,64))
        exact = tuple(point(x) for x in z)
        raw = []
        cum = point(0)
        truth = F(0)
        for i in range(5):
            p,q = ([F(rng.randrange(-5,6),5) for _ in range(rng.randrange(1,6))] for _ in range(2))
            v = cadd(evaluate(a,p),cmul((b,point(0)),evaluate(a,q)))
            t = cadd(evaluate(exact,p),cmul(const(alpha),evaluate(exact,q)))
            assert all(contains(vv,tt[0]) for vv,tt in zip(v,t))
            m,mt = mass(v),mass(t)[0]
            assert contains(m,mt) and mt >= 0
            raw.append((m,mt))
            cum,truth = add(cum,m),truth+mt
            assert contains(cum,truth)
            checks += 3
            cuts += 1
        # If the computed total lower bound is positive, normalize soundly.
        lo,hi = cum[0]-cum[1],cum[0]+cum[1]
        if lo>0:
            c, s = point(0), F(0)
            for m,t in raw:
                c,s = add(c,m),s+t
                assert (c[0]-c[1])/hi <= s/truth <= (c[0]+c[1])/lo
                checks += 1
        cases += 1
    for r in [F(k,19) for k in range(101)]:
        l,h = F(0),max(F(1),r)
        width = h-l
        for n in range(1,33):
            m = (l+h)/2
            if m*m<=r:
                l=m
            else:
                h=m
            assert 0<=l<=h and l*l<=r<=h*h
            assert h-l==width/2**n
            checks += 2
            roots += 1
    assert F(-1,2)+F(1,2)*1==0
    checks += 1
    print(f'PASS {checks} assertions; {cases} complex pair fixtures; {cuts} cumulative cuts; {roots} square-root steps')


if __name__ == '__main__':
    main()
