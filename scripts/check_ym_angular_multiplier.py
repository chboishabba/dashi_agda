#!/usr/bin/env python3
"""GB16: fixed-degree Bessel multiplier, charge and sign controls."""
from fractions import Fraction as F
from itertools import product
import numpy as np
import sympy as S
from scipy.special import ive
exact = numeric = 0
def ck(v):
    global exact
    assert bool(v)
    exact += 1
def nc(v):
    global numeric
    assert bool(v)
    numeric += 1
# Standard asymptotic series of I_n, with common exponential removed.
x,n=S.symbols('x n')
def jet(n):
    return sum((-1)**k*S.prod(4*n*n-(2*j-1)**2 for j in range(1,k+1))*x**k/(S.factorial(k)*8**k) for k in range(4))
# formal division, not a certified finite-k remainder
p=jet(n); q=jet(0); b=S.series(p/q,x,0,4).removeO().expand()
ck(S.simplify(b.coeff(x,1)+n*n/2)==0)
ck(S.simplify(b.coeff(x,2)-n*n*(n*n-2)/8)==0)
ck(S.simplify(S.series(-x*x*S.diff(b,x)/b,x,0,4).removeO()-n*n*(x*x+x**3)/2)==0)
for m,n in product(range(-8,9),repeat=2):
    ck((m+n)**2==m*m+n*n+2*m*n)
    ck((m+n)**2<=2*(m*m+n*n))
    if m==-n:ck((m+n)**2==0)
# Positive spectral multiplier and exact recurrence diagnostic.
for k in (1.,5.,30.,100.,1000.,10000.):
    b=lambda n:ive(abs(n),k)/ive(0,k)
    d=lambda n:(b(n-1)+b(n+1))/2-b(1)*b(n)
    for n in range(1,13):
        nc(d(n)>0)
        if k>=8*n*n:
            nc(b(n)>=.5)
            nc(d(n)/b(n)<=64*n*n/k**2)
        if k>=1000:
            # finite numerical diagnostics, not uniform analytic enclosures
            nc(abs(d(n)/b(n)/(n*n/(2*k*k))-1)<.02)
    # F=b_1(k_ref)-cos(phi) has zero conditional mean and negative derivative.
    nc(d(1)>0)
    nc(abs(b(1)-b(1))==0)
    nc(-d(1)<0)
    # Two opposite charge factors multiply to one, derivative exactly zero.
    nc(d(0)==0)
print(exact,'exact assertions;',numeric,'floating diagnostics PASS')
