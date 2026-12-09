#!/usr/bin/env python3
"""Exact arithmetic controls for collective physical-source estimates.
Does not verify donor hypotheses, continuous Wilson integration or a gap.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as s
checks = 0

def ck(x):
    global checks
    assert x
    checks += 1

# Taylor lower constant for 1-sinc on 0<E<=1 and sinc(1) upper.
ck(F(1,6)-F(1,120)>F(1,8))
ck(F(1)-F(1,6)+F(1,120)<F(7,8))
t,E=s.symbols('t E', positive=True)
ck(s.simplify(s.integrate((1-t)*s.sin(t*E),(t,0,1))-(1-s.sin(E)/E)/E)==0)
# Periodized exponential estimate: exact shell cardinalities.
for n in range(1,11):
    ck((2*n+1)**3-(2*n-1)**3==24*n*n+2)
    ck(sum(max(map(abs,k))==n for k in product(range(-n,n+1),repeat=3))==24*n*n+2)
# For d<=T, q=e^(-pi*T/d)<1/20. Using q^(1/2)<=1,
# alias sum <= 1+sum_{n>=1}(24n^2+2)*(1/20)^(n-1) < 34.
q=F(1,20)
a=1+24*(1+q)/(1-q)**3+2/(1-q)
ck(a<34)
for n in range(1,50):
    ck(1+sum((24*k*k+2)*q**(k-1) for k in range(1,n+1))<=a)
# Finite Fourier orthogonality and integrated squared trigonometric polynomial
# via exact coefficient extraction; random complex-integer coefficients.
rng=Random(408)
for _ in range(100):
    pts=rng.sample(list(product(range(-2,3),repeat=3)),rng.randrange(1,20))
    v={p:(rng.randrange(-8,9),rng.randrange(-8,9)) for p in pts}
    zero=(0,0); conv={}
    for p,(a,b) in v.items():
        for q,(c,d) in v.items():
            k=tuple(x-y for x,y in zip(p,q))
            u,w=conv.get(k,zero);conv[k]=(u+a*c+b*d,w+b*c-a*d)
    ck(conv[(0,0,0)]==(sum(a*a+b*b for a,b in v.values()),0))
    ck(all(conv[tuple(-i for i in k)]==(a,-b) for k,(a,b) in conv.items()))
# Massless shell comparison: integral r e^(-Tr)*(1-e^(-hr))^2 dr.
# Its leading tail is 6*h^2/T^4, not a positive exponential.
z,h=s.symbols('z h',positive=True)
expr=z**2-2*z**2/(1+h*z)**2+z**2/(1+2*h*z)**2
ck(s.series(expr,z,0,5).removeO().expand()==6*h*h*z**4)
for h0 in (F(1,3),F(1),F(2)):
    for T in range(1,61):
        r=F(1,T*T)-2/(T+h0)**2+1/(T+2*h0)**2
        ck(0<r<=6*h0*h0/T**4)
print(f'{checks} exact rational/symbolic assertions PASS')
