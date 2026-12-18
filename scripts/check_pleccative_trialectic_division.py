#!/usr/bin/env python3
"""Exact finite regression for the proposed trialectic division chart.
Not a kernel check, analytic completion, or reel operation-table claim.
"""
from fractions import Fraction as Q
from itertools import product

T = lambda a,b: (a-b,a)
R = lambda u,v: (v,v-u)
C = lambda a,b: (a-b,-b)
vals = [Q(i,3) for i in range(-9,10)]
n = 0
for a,b,c,d in product(vals,repeat=4):
    u,v = T(a,b)
    w,z = T(c,d)
    assert R(u,v) == (a,b)
    assert T(*C(a,b)) == (v,u)
    assert T(a+c,b+d) == (u+w,v+z)
    n += 1
print('PASS chart roundtrip/conjugation/addition',n)
n = 0
for q in [Q(2),Q(3),Q(5),Q(2,3),Q(1,2)]:
    for p,r,s in product(range(-5,6),repeat=3):
        u,v = q**(p-r),q**(p-s)
        assert (u==v==1) == (p==r==s)
        assert u*v == q**(2*p-r-s)
        assert u/v == q**(s-r)
        assert (u/q,v/q) == (q**(p-r-1),q**(p-s-1))
        n += 1
print('PASS directional powers',n)
for n in range(1,65):
    h = (3**n-1)//2
    m = 3**(n+1)
    assert 2*h+1 == 3**n
    assert (pow(2,3**n,m)+1)%m == 0
    assert (pow(2,3**n,m*3)+1)%(m*3) != 0
    assert pow(2,h,3) == (-1)**n%3
    assert (2*pow(4,h,m)+1)%m == 0
    assert (pow(-2,h+3**n,m)-pow(-2,h,m))%m == 0
    assert (pow(-2,h,m)**2*2+1)%m == 0
print('PASS 64 depths: exact valuation, alternating parity, principal-unit convergence and square limit')
