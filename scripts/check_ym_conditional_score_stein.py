#!/usr/bin/env python3
"""Exact S3 tilted Haar score coefficients and Gaussian Stein polynomial controls.
Not a continuous Wilson integral or a physical-scale mass gap test.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial
import sympy as s


def indices(d, m):
    if d == 0:
        yield ()
    else:
        for k in range(m + 1):
            for tail in indices(d - 1, m - k):
                yield (k,) + tail


def shift(a, i, k):
    b = list(a)
    b[i] += k
    return tuple(b)


def sphere(a):
    if any(k < 0 or k % 2 for k in a):
        return Q(0)
    h = [k // 2 for k in a]
    p = Q(1, factorial(sum(h) + 1))
    for k in h:
        p *= Q(factorial(2*k), 4**k * factorial(k))
    return p


checks = 0
for a in indices(4, 6):
    for i in (1, 2, 3):
        for k in range(10):
            # D_i=x0 d_i - xi d_0; Haar IBP on S3.
            # Coefficient k of E[D_i f exp(t x0)] = t E[x_i f exp(t x0)].
            l = (a[i]*sphere(shift(shift(a, i, -1), 0, k+1))
                 - a[0]*sphere(shift(shift(a, 0, k-1), i, 1))) / factorial(k)
            r = sphere(shift(shift(a, 0, k-1), i, 1))/factorial(k-1) if k else Q(0)
            assert l == r
            checks += 1

# Exact Gaussian generator inversion for arbitrary mixed monomials.
for d in (1, 2, 3):
    x = s.symbols('x:'+str(d))
    B = s.Matrix(d, d, lambda i, j: (i+2) if i == j else ((i+2*j)%3-1))
    C = B*B.T+s.eye(d)

    @lru_cache(None)
    def moment(a):
        if not any(a):
            return s.Integer(1)
        i = next(i for i, k in enumerate(a) if k)
        b = shift(a, i, -1)
        return sum(b[j]*C[i,j]*moment(shift(b,j,-1)) for j in range(d) if b[j])

    def gauss(p):
        return sum(c*moment(a) for a,c in s.Poly(p,*x).terms())

    def diffusion(f):
        return s.expand(sum(C[i,j]*s.diff(f,x[i],x[j]) for i,j in product(range(d),repeat=2)))

    def generator(f):
        return s.expand(diffusion(f)-sum(v*s.diff(f,v) for v in x))

    for a in indices(d,5):
        f = s.prod(v**k for v,k in zip(x,a))
        rhs = s.expand(f-gauss(f))
        u = s.Integer(0)
        for degree in range(sum(a),0,-1):
            h = sum(c*s.prod(v**k for v,k in zip(x,b)) for b,c in s.Poly(rhs,*x).terms() if sum(b)==degree)
            term = -h/degree
            u += term
            rhs = s.expand(rhs-generator(term))
        assert rhs == 0
        checks += 1
        assert s.expand(generator(u)-f+gauss(f)) == 0
        checks += 1
        assert gauss(generator(f)) == 0
        checks += 1

    # Pair sum/difference covariance without an independence assumption on a non-Gaussian law.
    M = s.BlockMatrix([[C,s.zeros(d)],[s.zeros(d),C]]).as_explicit()
    T = s.BlockMatrix([[s.eye(d),s.eye(d)],[s.eye(d),-s.eye(d)]]).as_explicit()
    assert T*M*T.T == 2*M
    checks += 1

print(f'{checks} exact assertions PASS')
