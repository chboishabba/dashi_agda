#!/usr/bin/env python3
"""Exact index-five mesh and polynomial transport controls, not Wilson integration."""
from fractions import Fraction as Q
from itertools import product
from math import prod
import sympy as s

R=s.Matrix([[Q(3,5),-Q(4,5)],[Q(4,5),Q(3,5)]])
B=s.Matrix([[2,-1],[1,2]])
C=R.T*B
checks=0
assert C==s.Matrix([[2,1],[-1,2]]) and B.det()==C.det()==5; checks+=1
assert R*C==B and B.T*B==5*s.eye(2); checks+=1
for x,y in product(range(-20,21),repeat=2):
    v=s.Matrix([x,y]); u=R.T*v
    assert all(t.q==1 for t in u)==((x-2*y)%5==0); checks+=1
    for A,sign in ((B,-1),(C,1)):
        j=(x+sign*2*y)%5
        w=A.inv()*(v-s.Matrix([j,0]))
        assert all(t.q==1 for t in w); checks+=1
# Five characters, exactly modulo the fifth cyclotomic polynomial.
z=s.symbols('z'); phi=s.Poly(s.cyclotomic_poly(5,z),z)
for j,k in product(range(5),repeat=2):
    p=s.Poly(sum(z**((j-k)*r%5) for r in range(5))-5*int(j==k),z)
    assert p.rem(phi).is_zero; checks+=1

def weights(t,m):
    return [prod((t-k)/Q(j-k) for k in range(m) if k!=j) for j in range(m)]

for A in (B,C):
    for r in range(5):
        t,u=map(Q,A.inv()*s.Matrix([r,0]))
        for m in range(1,13):
            w,v=weights(t,m),weights(u,m)
            for k in range(m):
                assert sum(w[j]*j**k for j in range(m))==t**k;checks+=1
                assert sum(v[j]*j**k for j in range(m))==u**k;checks+=1
            # Total-degree moments, including cross terms.
            for k in range(m):
                for l in range(m-k):
                    assert sum(w[j]*v[h]*j**k*h**l for j,h in product(range(m),repeat=2))==t**k*u**l; checks+=1
# Actual free square-lattice quartic orientation difference is not zero.
assert (1-(Q(3,5)**4+Q(4,5)**4))/12==Q(24,625); checks+=1
print(f'{checks} exact assertions PASS')
