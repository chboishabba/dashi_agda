#!/usr/bin/env python3
"""Exact rational source check of the native two-sided connected centering.
Finite positive measures only. Not SU(N), continuum, or Agda acceptance.
"""
from fractions import Fraction as Q
from random import Random

def check(seed):
    rng=Random(seed);nx,ny=3,4
    j=[[Q(rng.randint(1,17),rng.randint(1,19))
        for _ in range(ny)] for _ in range(nx)]
    f=[Q(rng.randint(-10,10),rng.randint(1,13)) for _ in range(nx)]
    g=[Q(rng.randint(-10,10),rng.randint(1,13)) for _ in range(ny)]
    a=[sum(row) for row in j]
    b=[sum(j[x][y] for x in range(nx)) for y in range(ny)]
    z=sum(a)
    c=[[z*j[x][y]-a[x]*b[y] for y in range(ny)] for x in range(nx)]
    checks=0
    for x in range(nx): assert sum(c[x])==0;checks+=1
    for y in range(ny): assert sum(c[x][y] for x in range(nx))==0;checks+=1
    def mark(v,w):
        return sum(c[x][y]*v[x]*w[y] for x in range(nx) for y in range(ny))
    covariance=z*sum(j[x][y]*f[x]*g[y] for x in range(nx) for y in range(ny))
    covariance-=sum(a[x]*f[x] for x in range(nx))*sum(b[y]*g[y] for y in range(ny))
    assert mark(f,g)==covariance;checks+=1
    for _ in range(6):
        left=Q(rng.randint(-40,40),rng.randint(1,13))
        right=Q(rng.randint(-40,40),rng.randint(1,13))
        ff=[x-left for x in f]; gg=[x-right for x in g]
        assert mark(ff,g)==covariance;checks+=1
        assert mark(f,gg)==covariance;checks+=1
        assert mark(ff,gg)==covariance;checks+=1
        upper=sum(abs(c[x][y])*abs(ff[x])*abs(gg[y])
                  for x in range(nx) for y in range(ny))
        assert abs(covariance)<=upper;checks+=1
    return checks

if __name__=="__main__":
    n=sum(check(seed) for seed in range(64))
    assert n==2048
    print(f"PASS {n}/2048 rational original two-sided marginal assertions")
