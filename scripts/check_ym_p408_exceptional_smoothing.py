#!/usr/bin/env python3
"""Rational checks of physical-time smoothing and trace-gap comparison.
Finite controls only; the Wilson cube admission and regular cut gap are not tested.
"""
from fractions import Fraction as F
from itertools import product
import sympy as S

count = 0
# x^n(1-x^b) <= b/(n+b) for every x in [0,1].
for n, b, k in product((1,2,4,8,16,32,64), (1,2,3,5,8), range(65)):
    x = F(k,64)
    assert x**n*(1-x**b) <= F(b,n+b)
    count += 1
# Exact norm comparison: with d=z^2, gamma<=1, the 2x2 energy-normalized
# matrix is bounded above by (1+z)/((1-d)*gamma) I.
# Avoid irrational entries by using the unnormalized g,e quadratic form.
for z, gamma in product((F(0),F(1,16),F(1,8),F(1,4),F(1,2),F(3,4),F(15,16)), (F(1,64),F(1,8),F(1,2),F(1))):
    d = z*z
    # Set exceptional error norm e = sqrt(1-d)^(-1) v.
    # Norm bound = [g^2+2z*g*v+v^2]/(1-d).
    # Energy lower = gamma*g^2+v^2.
    a = z
    b = (1+z)/gamma-1
    assert a>=0 and b>=0 and a*b>=z*z
    count += 3
    for g,v in product(range(8),repeat=2):
        assert (1-z)*gamma*(g*g+2*z*g*v+v*v) <= (1-d)*(gamma*g*g+v*v)
        count += 1
# Actual positive symmetric stochastic controls. B is a single state,
# retained trace/full spectral comparison by exact characteristic roots.
for k,j in product(range(1,8),range(1,8)):
    # Symmetric mixture of identity, complete refresh, and pair refresh.
    u=S.Rational(k,20); v=S.Rational(j,20)
    T=(1-u-v)*S.eye(3)+u*S.ones(3)/3+v*S.Matrix([[S.Rational(1,2),S.Rational(1,2),0],[S.Rational(1,2),S.Rational(1,2),0],[0,0,1]])
    for n in (1,2,4,8):
        P=T**n; A=P[:2,:2]; L=P[2:,:2]; D=P[2,2]; tr=A+L.T*L/(1-D)
        gamma=2*tr[0,1]
        # Original eigenvalues: 1, (1-u)^n, (1-u-v)^n.
        kappa=1-(1-u)**n
        assert kappa<=gamma
        # kappa >= (1-sqrt(D))*gamma, checked without radicals.
        assert kappa>=gamma or (gamma-kappa)**2<=D*gamma**2
        # Return compression norm and tail, exact rank-one check.
        assert (L*L.T)[0,0]/(1-D)<=D
        count+=3
print(f'{count} exact assertions PASS')
