#!/usr/bin/env python3
"""Exact product-sphere coefficients for the original two-tail Wilson chart."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod
from random import Random

Z = (0,) * 8

def add(*ps):
    out = {}
    for p in ps:
        for k, v in p.items():
            out[k] = out.get(k, Q(0)) + v
    return {k: v for k, v in out.items() if v}

def mul(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            k = tuple(i+j for i,j in zip(a,b))
            out[k] = out.get(k, Q(0)) + x*y
    return {k: v for k,v in out.items() if v}

def var(i):
    return {tuple(int(j == i) for j in range(8)): Q(1)}

def lin(c, offset):
    return add(*[{k: a*v for k,v in var(i+offset).items()} for i,a in enumerate(c)])

def sphere(p):
    if any(i % 2 for i in p):
        return Q(0)
    h = tuple(i//2 for i in p)
    m = sum(h)
    return Q(prod(factorial(2*i)//factorial(i) for i in h), 4**m * factorial(m+1))

def moment(p):
    return sum((v*sphere(k[:4])*sphere(k[4:]) for k,v in p.items()), Q(0))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def mv(O,x):
    return [dot(row,x) for row in O]

def bounds(b):
    # exp(23*b) <= 1/(1-23*b) for 23*b<1.
    exp_cap = 1/(1-23*b)
    m2 = Q(243,4)
    r2 = exp_cap*b*b*m2/2
    r3 = exp_cap*b**3*23*m2/6
    df = b*b*Q(121,16) + r3 + b*r2/4
    dg = b*Q(11,4) + b*b*Q(11,16) + r3
    return df, dg, df*dg

def main():
    rng = Random(369)
    points = [(Q(1),Q(0),Q(0),Q(0)),(Q(3,5),Q(4,5),Q(0),Q(0)),(Q(1,2),)*4]
    checks = 0
    for case in range(24):
        A = [Q(rng.randrange(-5,6)) for _ in range(4)]
        B = [Q(rng.randrange(-5,6)) for _ in range(4)]
        g = points[case%len(points)]
        O = [[Q(3,5),Q(-4,5),Q(0),Q(0)],[Q(4,5),Q(3,5),Q(0),Q(0)],
             [Q(0),Q(0),Q(1),Q(0)],[Q(0),Q(0),Q(0),Q((-1)**case)]]
        assert all(dot(O[i],O[j]) == int(i==j) for i,j in product(range(4),repeat=2))
        assert dot(A,A)<=121 and dot(B,B)<=121 and dot(g,g)==1
        F = add(*[mul(var(i),lin(O[i],4)) for i in range(4)])
        G = lin(g,0)
        S = add(lin(A,0),lin(B,4),F)
        S2 = mul(S,S)
        FG = mul(F,G)
        targets = [(S,0),(F,0),(G,0),(FG,0),(S2,(dot(A,A)+dot(B,B)+1)/4),
                   (mul(F,S),Q(1,4)),(mul(G,S),dot(g,A)/4),
                   (mul(F,S2),dot(A,mv(O,B))/8),(mul(G,S2),dot(g,mv(O,B))/8),
                   (mul(FG,S),dot(g,mv(O,B))/16)]
        for p,target in targets:
            assert moment(p)==target, (case,moment(p),target)
            checks += 1
    for b in (Q(1,128),Q(1,64),Q(1,32)):
        df,dg,bound = bounds(b)
        for trial in range(64):
            weights = [Q(rng.randrange(1,10)) for _ in range(5)]
            z = sum(weights)
            p = [w/z for w in weights]
            f = [b/4 + df*Q(rng.randrange(-10,11),10) for _ in p]
            g = [dg*Q(rng.randrange(-10,11),10) for _ in p]
            cov = dot(p,[x*y for x,y in zip(f,g)]) - dot(p,f)*dot(p,g)
            assert abs(cov)<=bound
            checks += 1
        print('beta',b,'DF',float(df),'DG',float(dg),'complement covariance bound',float(bound))
    print('PASS',checks,'counted exact checks')

if __name__ == '__main__':
    main()
