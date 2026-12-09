#!/usr/bin/env python3
"""Exact local tree path, conditional normalization and patch estimates.
Not continuous Wilson integration or a proof of the analytic halo input.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter


def add(x, i):
    return tuple(v + (j == i) for j, v in enumerate(x))


def boundary(word, dim):
    x = (0,) * dim
    result = Counter()
    for i in word:
        result[x, i] += 1
        x = add(x, i)
    return result, x


def run():
    checks = 0
    # Lexicographic tree transport of an adjacent coarse edge: slide its
    # last step left through the later-axis runs, recording actual faces.
    for dim in (2, 3, 4):
        for R in (1, 2, 3, 4):
            for x in product(range(R + 1), repeat=dim):
                w = [i for i in range(dim) for _ in range(x[i])]
                for i in range(dim):
                    if x[i] == R:
                        continue
                    word = w + [i]
                    start, end = boundary(word, dim)
                    faces = Counter()
                    swaps = 0
                    p = len(word) - 1
                    while p and word[p - 1] > i:
                        j = word[p - 1]
                        root = boundary(word[:p-1], dim)[1]
                        # oriented difference j,i versus i,j
                        faces[root, j] += 1
                        faces[add(root, j), i] += 1
                        faces[root, i] -= 1
                        faces[add(root, i), j] -= 1
                        word[p-1:p+1] = [i, j]
                        p -= 1; swaps += 1
                    target, end2 = boundary(word, dim)
                    assert word == sorted(word) and end == end2; checks += 1
                    assert swaps == sum(x[i+1:]) <= (dim-1)*R; checks += 1
                    assert all(start[e]-target[e] == faces[e] for e in set(start)|set(target)|set(faces)); checks += 1
    # Conditional bad mass, averaging over a finite actual exterior law.
    # The restricted conditional is normalized for each exterior separately.
    for weights in product(range(1,4),repeat=4):
        z=sum(weights); p=[F(w,z) for w in weights]
        for f in product((-1,0,1),repeat=4):
            full=sum(p[i]*f[i] for i in range(4))
            # exterior is index // 2; good interior is the first state
            proxy=sum((p[2*j]+p[2*j+1])*f[2*j] for j in range(2))
            bad=p[1]+p[3]
            assert abs(full-proxy)<=2*bad; checks+=1
    # Boundary summation in a 4D cube: polynomial number of anchors,
    # exponential distance factor. Exact dyadic weights as comparator.
    for R in range(1,80):
        count=(2*R+3)**4-(2*R+1)**4
        assert count<= 128*(R+2)**3; checks+=1
        # choose a slower exponential with an explicit finite budget
        assert F(count,2**R)<= F(16384,2**(R//2)); checks+=1
    # Beta=R^3 (integer scale witnesses): beta/R^2 = R, and P^2
    # for P=beta^(1/8) on beta=n^24 is n^6.
    for n in range(1,24):
        beta=n**24; R=n**8; P=n**3
        assert beta==R**3 and beta//R**2==R; checks+=1
        assert P**8==beta and P**2<=R; checks+=1
        assert P**3 <= n**12; checks+=1
    # Two different regular exterior values: exact inverse of a strictly
    # positive banded Dirichlet Hessian, with shared interior sources.
    # H=I-(left+right)/4. The Neumann path bound on the response to
    # a boundary force at index 0 is 2*(1/2)^distance times its norm.
    for n in range(2,33):
        diag=[F(1)]*n; rhs=[F(1,4)]+[F(0)]*(n-1)
        for i in range(1,n):
            a=F(-1,4)/diag[i-1]
            diag[i]-=a*F(-1,4); rhs[i]-=a*rhs[i-1]
        x=[F(0)]*n; x[-1]=rhs[-1]/diag[-1]
        for i in range(n-2,-1,-1):
            x[i]=(rhs[i]+x[i+1]/4)/diag[i]
        for i in range(n):
            assert x[i]-(x[i-1] if i else F(0))/4-(x[i+1] if i+1<n else F(0))/4 == (F(1,4) if not i else 0); checks+=1
            assert 0<=x[i]<=F(1,2**(i+1)); checks+=1
    # Labelled finite differences of a polynomial of degree n+1.
    # For f(x)=a*x^n+b*x^(n+1), the n-fold forward quotient has
    # the exact error b*h*n!*n*(n+1)/2.
    from math import comb, factorial
    for n in range(1,9):
        for a,b in product(range(-2,3),repeat=2):
            for h in (F(1,4),F(1,16),F(1,64)):
                d=sum((-1)**(n-k)*comb(n,k)*(a*(k*h)**n+b*(k*h)**(n+1)) for k in range(n+1))/h**n
                assert d==a*factorial(n)+b*h*factorial(n)*n*(n+1)/2; checks+=1
    print('PASS',checks,'exact integer/rational checks')

if __name__=='__main__': run()
