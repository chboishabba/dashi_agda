#!/usr/bin/env python3
"""Exact rational blocked first-return controls; not a Wilson mass-gap test."""
from fractions import Fraction as F
from math import factorial
checks=0

def ck(x):
    global checks
    assert x
    checks+=1

def returns(u):
    f=[F(0)]
    for n in range(1,len(u)):
        f.append(u[n]-sum(f[j]*u[n-j] for j in range(1,n)))
    return f

# Gapless probability density (d+1)(1-x)^d on [0,1].
# u_n = (d+1)! / ((n+1)...(n+d+1)).
def moment(d,n):
    return F(factorial(d+1)*factorial(n),factorial(n+d+1))
for d in (2,3,7):
    for b in (1,3,9,27):
        u=[moment(d,b*n) for n in range(41)]
        f=returns(u)
        for n in range(1,len(u)):
            ck(0 <= f[n] <= u[n])
            ck(u[n]==sum(f[j]*u[n-j] for j in range(1,n+1)))
            ck(u[n]<=F(factorial(d+1),(b*n)**(d+1)))
        R=sum(f)
        # For s=d+1, sum_{n>=1} n^-s <= 1+1/(s-1).
        ck(R<=F(factorial(d+1),b**(d+1))*(1+F(1,d)))
print(f'{checks} exact rational assertions PASS')
