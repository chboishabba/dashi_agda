#!/usr/bin/env python3
"""Exact finite positive-kernel controls, not compact Wilson integration."""
from fractions import Fraction as Q
from random import Random
from itertools import product

rng = Random(9811)
checks = 0

def check(x):
    global checks
    assert x
    checks += 1

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def rows(a,h):
    return [[Q(x*y, sum(z*w for z,w in zip(row,h))) for x,y in zip(row,h)] for row in a]

def tv(x,y):
    return sum(abs(a-b) for a,b in zip(x,y))/2

def odds(a):
    n=len(a); m=len(a[0])
    return max(Q(a[i][k]*a[j][l],a[i][l]*a[j][k]) for i,j,k,l in product(range(n),range(n),range(m),range(m)))

for n in (2,3,4,5):
    for _ in range(24):
        # Positive symmetric PSD joint density; row normalization yields a
        # reversible positive transfer with nonuniform stationary measure.
        a=[[Q(rng.randrange(1,10)) for _ in range(n)] for _ in range(n)]
        k=matmul(a,list(map(list,zip(*a))))
        rowmass=list(map(sum,k)); z=sum(rowmass)
        pi=[x/z for x in rowmass]
        p=rows(k,[1]*n)
        r=odds(p)
        for _ in range(4):
            h=[rng.randrange(1,20) for _ in range(n)]
            m=rows(k,h)
            for i,j in product(range(n),repeat=2):
                d=tv(m[i],m[j]); check((1+d)**2 <= r*(1-d)**2)
        pb=p
        for b in range(1,7):
            rb=odds(pb)
            check(rb<=r)
            check([sum(pi[i]*pb[i][j] for i in range(n)) for j in range(n)]==pi)
            for i,j in product(range(n),repeat=2):
                check(pi[j]/rb<=pb[i][j]<=pi[j]*rb)
            check(1<=sum(pb[i][i] for i in range(n))<=rb)
            if rb>1:
                residual=[[ (pb[i][j]-pi[j]/rb)/(1-1/rb) for j in range(n)] for i in range(n)]
                check(all(min(row)>=0 and sum(row)==1 for row in residual))
                check([sum(pi[i]*residual[i][j] for i in range(n)) for j in range(n)]==pi)
            pb=matmul(pb,p)
print(f'{checks} exact finite-kernel assertions PASS')
