#!/usr/bin/env python3
"""Exact arithmetic for the v4 Corollary 7 fractional-volume ascent.
No Wilson partition function or continuum estimate is evaluated here.
"""
from fractions import Fraction as Q

checks = 0

def check(condition):
    global checks
    assert condition
    checks += 1

# If delta=1-Tr(rho^2) <= 1/256, the top normalized weight
# p0>=1-delta>1/2 and delta>=2p0(1-p0). For D=1/p0-1,
# the latter is increasing in D on [0,1].
delta = Q(1,256)
d0 = Q(1,500)
check(delta < Q(1,2))
check(delta/(1-delta) < 1)
check(2*d0/(1+d0)**2 > delta)
# floor(5T/4)/T belongs to [1249/1000,5/4] for T>=1000.
for T in range(1000,2000):
    k=Q(5*T//4,T)
    check(Q(1249,1000)<=k<=Q(5,4))
    check((2*k-1)**3<=Q(27,8))
A=Q(27,8)
check(A*d0<1)
L=A/(1-A*d0)
check(L==Q(13500,3973))
check(L**1250*d0**249 < Q(99,100)**1000)
# If D<=d0, D_next<=L^(5/4) D^(1249/1000).
# Exact rational upper enclosures on a 10^-9 grid, raising to power 1000.
M=10**9
x=M//500
bounds=[x]
for _ in range(17):
    lhs=L.numerator**1250*x**1249
    factor=L.denominator**1250*M**249
    lo,hi=0,x
    check(lhs<=factor*hi**1000)
    while lo<hi:
        mid=(lo+hi)//2
        if lhs<=factor*mid**1000:
            hi=mid
        else:
            lo=mid+1
    check(lhs<=factor*hi**1000)
    check(hi<=x)
    x=hi
    bounds.append(x)
check(Q(x,M)<Q(1,8192))
check(Q(5,4)**17<45)
print('D upper bounds (units 1e-9):', bounds)
print(f'{checks} exact assertions PASS')
