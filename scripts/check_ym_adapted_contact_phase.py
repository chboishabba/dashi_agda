#!/usr/bin/env python3
"""Exact finite probability and spectral comparators, not Wilson integration."""
from fractions import Fraction as Q
from itertools import product
import sympy as S

checks = 0
for k in range(1, 17):
    states = list(product(range(2), repeat=3))
    w = [Q(k+i+1, 8*k+36) for i in range(8)]
    def ip(f,g):
        return sum(a*b*c for a,b,c in zip(w,f,g))
    def cond(f,j):
        return [sum(w[t]*f[t] for t,y in enumerate(states) if y[j:]==x[j:])/sum(w[t] for t,y in enumerate(states) if y[j:]==x[j:]) for x in states]
    F = [Q((i+1)**2-k*i, 7) for i in range(8)]
    G = [Q((i+2)*(i-k), 11) for i in range(8)]
    ds = [[a-b for a,b in zip(cond(F,j),cond(F,j+1))] for j in range(3)]
    es = [[a-b for a,b in zip(cond(G,j),cond(G,j+1))] for j in range(3)]
    for j in range(3):
        assert cond(ds[j],j+1)==[0]*8; checks+=1
        assert cond(ds[j],j)==ds[j]; checks+=1
        for l in range(3):
            if j!=l:
                assert ip(ds[j],es[l])==0; checks+=1
    assert ip(F,G)-ip(F,[1]*8)*ip(G,[1]*8)==sum(ip(a,b) for a,b in zip(ds,es)); checks+=1
    # Retained conditional score, exact projection of a vertical redundant mark.
    assert cond(ds[0],2)==[0]*8; checks+=1
    # A finite spectral mixture: time-shift moment ratios expose any slow mode.
    q=Q(1,2); lam=[Q(1,4),Q(3,4),Q(1)]; mass=[Q(k,20),Q(1,20),Q(1,40)]
    moments=[sum(a*b**n for a,b in zip(mass,lam)) for n in range(5)]
    D=S.Matrix(3,3,lambda i,j:S.Rational(q*moments[i+j]-sum(a*b**(i+j+1) for a,b in zip(mass,lam))))
    for j in range(3):
        z=S.Matrix([S.prod((S.Symbol('x')-S.Rational(lam[l]))/(S.Rational(lam[j])-S.Rational(lam[l])) for l in range(3) if l!=j).expand().coeff(S.Symbol('x'),i) for i in range(3)])
        assert (z.T*D*z)[0]==S.Rational(mass[j]*(q-lam[j])); checks+=1
    # A positive raw one-slab difference for a single vector is not a spectral bound.
    assert Q(1,2)*(Q(9,10)+Q(1,10))-(Q(9,10)*Q(1,4)+Q(1,10)*Q(3,4))>0; checks+=1
print(f'{checks} exact assertions PASS')
