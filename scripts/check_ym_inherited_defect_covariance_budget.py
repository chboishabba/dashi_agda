#!/usr/bin/env python3
"""Exact finite checks of the inherited-defect change-of-measure budget.

Source: all-depth YM proof section 29. Synthetic finite probability towers,
not original continuous Wilson Haar integration or a physical gap test.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def expectation(weights, values):
    return sum((w * v for w, v in zip(weights, values)), Q(0))


def conditional(weights, values, cells):
    mass, numerator = {}, {}
    for w, v, c in zip(weights, values, cells):
        mass[c] = mass.get(c, Q(0)) + w
        numerator[c] = numerator.get(c, Q(0)) + w * v
    return [numerator[c] / mass[c] if mass[c] else Q(0) for c in cells]


def increments(values):
    return [[b - a for a, b in zip(lo, hi)]
            for lo, hi in zip(values, values[1:])]


def squared(values):
    return [v * v for v in values]


def cov(weights, f, g):
    return expectation(weights, [a*b for a,b in zip(f,g)]) - expectation(weights, f)*expectation(weights, g)


def check(weights, bad, cells, f, g):
    eps = sum(w for w, b in zip(weights, bad) if b)
    assert 0 <= eps <= Q(1,2)
    nu = [Q(0) if b else w/(1-eps) for w,b in zip(weights,bad)]
    r = [conditional(weights, bad, c) for c in cells]
    sig2 = eps/(1-eps)
    checks = 0
    for t in (Q(1,4), Q(1,2), Q(3,4), Q(1)):
        hit = [max(v) >= t for v in zip(*r)]
        assert expectation(weights, hit)*t <= eps
        checks += 1
    towers = []
    for mark in (f,g):
        cap = max(map(abs,mark))
        x = [conditional(weights, mark, c) for c in cells]
        z = [conditional(nu, mark, c) for c in cells]
        d,e = increments(x), increments(z)
        for j in range(len(cells)):
            assert all(abs(a-b)<=4*cap*p for a,b,p in zip(x[j],z[j],r[j]))
            checks += len(weights)
        v = [sum(y*y for y in row) for row in zip(*d)]
        assert expectation(weights,squared(v)) <= 9*cap**4
        checks += 1
        delta = sum(expectation(nu,squared([a-b for a,b in zip(i,j)])) for i,j in zip(e,d))
        assert delta**2 <= 625*cap**4*sig2
        checks += 1
        towers.append((cap,x,z,d,e))
    mf,x,z,d,e=towers[0]; mg,y,h,k,l=towers[1]
    old=[expectation(weights,[a*b for a,b in zip(i,j)]) for i,j in zip(d,k)]
    new=[expectation(nu,[a*b for a,b in zip(i,j)]) for i,j in zip(e,l)]
    old0=cov(weights,x[0],y[0]);new0=cov(nu,z[0],h[0])
    assert old0+sum(old)==cov(weights,f,g)
    assert new0+sum(new)==cov(nu,f,g)
    change=sum(abs(a-b) for a,b in zip(old,new))
    assert change**4 <= (16*mf*mg)**4*sig2
    assert abs(old0-new0) <= 14*mf*mg*eps
    assert (change+abs(old0-new0))**4 <= (32*mf*mg)**4*sig2
    return checks+5


def run():
    rng=Random(369)
    checks=cases=0
    for depth in range(1,6):
        n=2**depth
        cells=[[i>>(depth-j) for i in range(n)] for j in range(depth+1)]
        for rep in range(40):
            raw=[rng.randrange(1,20) for _ in range(n)]
            weights=[Q(w,sum(raw)) for w in raw]
            bad=[False]*n
            for i in rng.sample(range(n),n):
                if rng.randrange(3)==0 and sum(w for w,b in zip(weights,bad) if b)+weights[i]<=Q(1,2):
                    bad[i]=True
            f=[Q(rng.randrange(-7,8),3) for _ in range(n)]
            g=[Q(rng.randrange(-7,8),5) for _ in range(n)]
            checks+=check(weights,bad,cells,f,g);cases+=1
    # Reblocking a rare label by OR is NOT a sparse coarse-event theorem.
    p=Q(1,100)
    assert 1-(1-p)**(4**4)>Q(9,10)
    checks+=1
    print('PASS',cases,'finite towers;',checks,'exact rational assertions')
    print('Scope: conditional normalization, signed covariance budgets, rare-event reblocking negative control; no Wilson integral.')


if __name__=='__main__':
    run()
