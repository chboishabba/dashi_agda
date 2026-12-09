#!/usr/bin/env python3
"""Finite exact checks of multiscale score/inverse budgets; not Wilson integration."""
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

checks = 0
def check(ok):
    global checks
    assert ok
    checks += 1

# A finite range positive Gram with spectrum in [1,5] and Neumann ratio 4/5.
# Check the exact truncated inverse and its finite propagation on periodic cycles.
for n in (9, 15, 23):
    def H(x):
        return [3*x[i]-x[(i-1)%n]-x[(i+1)%n] for i in range(n)]
    v = [F(i==0) for i in range(n)]
    h = [F(0)]*n
    for k in range(1, 13):
        h = [a+b/5 for a,b in zip(h,v)]
        v = [a-b/5 for a,b in zip(v,H(v))]
        check([F(i==0)-a for i,a in enumerate(H(h))] == v)
        check(sum(a*a for a in v) <= F(4,5)**(2*k))
        for i in range(n):
            if min(i,n-i)>k:
                check(v[i]==0 and h[i]==0)

# Exact composition derivative budget: a scalar cubic local chart jet.
# Majorant uses ordinary Taylor coefficients; induction tests full composition.
for degree in range(2,8):
    a = [F(0),F(1)]+[F(0)]*(degree-1)
    def mul(a,b):
        return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(degree+1)]
    for j in range(1,9):
        aa=mul(a,a); aaa=mul(aa,a)
        a=[2*x+y+z for x,y,z in zip(a,aa,aaa)]
        for k in range(1,degree+1):
            check(0<=a[k]<=F(8)**(k*j))

# Conditional Gaussian cumulant cancellation at orders 3..8: log series
# of the moment generating function of a real Gaussian with arbitrary mean.
from math import factorial
rng=Random(369)
for _ in range(40):
    m=F(rng.randrange(-4,5),3); v=F(rng.randrange(0,7),5)
    N=8
    a=[sum(m**(k-2*j)*(v/2)**j/F(factorial(k-2*j)*factorial(j))
           for j in range(k//2+1)) for k in range(N+1)]
    b=[F(0)]*(N+1)
    for k in range(1,N+1):
        b[k]=a[k]-sum((j*b[j]*a[k-j] for j in range(1,k)),F(0))/k
    check(b[1]==m and b[2]==v/2)
    for k in range(3,N+1): check(b[k]==0)
print(f'{checks} exact assertions PASS')
