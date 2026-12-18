#!/usr/bin/env python3
"""Algebraic TT nonidentification, reaction invariants and toroidal continuity."""
import sympy as S
from itertools import product

# Connected unit-exchange reaction network on a finite interval of KK levels.
# Separate flavor counts and the sum of compact momenta are its additive invariants.
flavors=3; levels=list(range(-3,4)); labels=list(product(range(flavors),levels)); idx={v:i for i,v in enumerate(labels)}
rows=[]
for a,b in product(range(flavors),repeat=2):
    for n,m in product(levels[1:],levels[:-1]):
        row=[0]*len(labels)
        for v,c in [((a,n),-1),((b,m),-1),((a,n-1),1),((b,m+1),1)]:row[idx[v]]+=c
        rows.append(row)
D=S.Matrix(rows); invariants=[S.Matrix([int(a==b) for a,n in labels]) for b in range(flavors)]+[S.Matrix([n for a,n in labels])]
assert all(D*v==S.zeros(D.rows,1) for v in invariants)
assert len(D.nullspace())==flavors+1
# This complete reaction graph is a conditional algebraic example, not a rate calculation.

# Three quadratic TT kinetic extensions with the same zero-mode coefficient.
f,p2,R=S.symbols('f p2 R',positive=True); levels=[-1,0,1]
Db=S.diag(*[f*(p2+n*n/R**2) for n in levels]); u=S.ones(3,1)
P0=S.diag(0,1,0); K0=Db+(1-f)*p2*P0; Ku=Db+(1-f)*p2*S.eye(3)
assert S.simplify(K0[1,1]-p2)==S.simplify(Ku[1,1]-p2)==0
assert S.simplify(K0[0,0].subs(p2,-1/R**2))==0
assert S.simplify(Ku[0,0].subs(p2,-f/R**2))==0
Kloc=Db+(1-f)*p2*u*u.T
v=Db.inv()*u; den=1+(1-f)*p2*(u.T*v)[0]
G=Db.inv()-(1-f)*p2*v*v.T/den
assert (Kloc*G-S.eye(3)).applyfunc(S.simplify)==S.zeros(3)
assert S.simplify(S.limit(p2*G[1,1],p2,0))==1
assert S.simplify(Kloc[0,2])==(1-f)*p2

# W42 toroidal poloidal-current streamfunction and two-carrier continuity.
s,z=S.symbols('s z',positive=True); psi=S.Function('psi')(s,z)
Jr=-S.diff(psi,z)/s; Jz=S.diff(psi,s)/s
assert S.simplify(S.diff(s*Jr,s)/s+S.diff(Jz,z))==0
assert S.simplify(Jr*S.diff(psi,s)+Jz*S.diff(psi,z))==0
rho,N,Q,J=S.symbols('rho N Q J',real=True,positive=True)
np=(N+rho/Q)/2; nm=(N-rho/Q)/2; vp=J/(2*Q*np); vm=-J/(2*Q*nm)
assert S.simplify(Q*(np-nm)-rho)==0
assert S.simplify(Q*(np*vp-nm*vm)-J)==0
assert S.simplify(np*vp+nm*vm)==0
print('PASS: connected reaction invariants, distinct TT kernels, rank-one propagator, poloidal stream continuity')
