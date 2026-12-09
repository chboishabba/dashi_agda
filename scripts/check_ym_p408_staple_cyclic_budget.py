#!/usr/bin/env python3
"""Exact finite C3 screening and actual six-staple exchange coefficient controls."""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as s
rng=Random(408)
checks=0

def ck(ok):
    global checks
    assert ok
    checks+=1

# For c=cos(delta), squared staple strengths.
# 6 + sqrt(A) >= 2 sqrt(B), sqrt(A) >= C, sqrt(B) >= C.
for i in range(-100,101):
    c=F(i,100); A=20+16*c; B=26+10*c; C=4+2*c
    ck(A-C*C==4*(1-c*c)); ck(B-C*C==(1-c)*(10+4*c)); ck(A>=C*C and B>=C*C and C>=0)
    # Squaring the first inequality reduces exactly to sqrt(A)>=4+2c.
    ck(4*B-36-A==12*C)

# Exact scaled compact-trial quadratic action, with c=(1,-1,0) in each replica.
v=(1,-1,0)
for g,h in product(range(3),repeat=2):
    corr=sum(v[(r+g)%3]*v[(r+h)%3] for r in range(3))
    E=sum(F(1,2)*(v[(r+g)%3]**2+v[(r+h)%3]**2)-F(1,12)*(v[(r+g)%3]+v[(r+h)%3])**2 for r in range(3))
    ck(corr==(2 if g==h else -1)); ck(E==(F(4,3) if g==h else F(11,6)))
    ck(sum(F(1,2)*(v[(r+g)%3]-v[(r+h)%3])**2 for r in range(3))==(0 if g==h else 3))
x=s.symbols('x',real=True)
ck(s.series(s.sqrt(20+16*s.cos(x)),x,0,4).removeO()==6-s.Rational(2,3)*x*x)
ck(s.series(s.sqrt(26+10*s.cos(x)),x,0,4).removeO()==6-s.Rational(5,12)*x*x)
ck(s.series(4+2*s.cos(x),x,0,4).removeO()==6-x*x)

# Cyclotomic arithmetic Q(zeta), zeta^2=-1-zeta.
z=[(F(1),F(0)),(F(0),F(1)),(F(-1),F(-1))]
def add(a,b): return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1]
def sc(t,a):return t*a[0],t*a[1]
def sm(xs):
    a=(F(0),F(0))
    for x in xs:a=add(a,x)
    return a
def dot(a,b):return sum(x*y for x,y in zip(a,b))%3
def vv(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def ft(f,u,states):return sc(F(1,len(states)),sm(sc(f[x],z[-dot(u,x)%3]) for x in states))
# Toy finite character gluing: trial edge (0,1), flag edge (1,2).
# The full trial span fails to contain a source-to-target character until flag 1 activates.
X=list(product(range(3),repeat=3)); zero=(F(0),F(0)); u=(1,0,2)
for _ in range(20):
    a=[F(rng.randrange(1,10)) for _ in range(3)]
    b=[F(rng.randrange(1,10)) for _ in range(3)]
    A={x:a[(x[0]-x[1])%3] for x in X}; B={x:b[(x[1]-x[2])%3] for x in X}
    AB={x:A[x]*B[x] for x in X}
    fa={w:ft(A,w,X) for w in X}; fb={w:ft(B,w,X) for w in X}
    ck(fa[u]==zero)
    ck(all(fa[w]==zero for w in X if w[2]!=0))
    for w in X:
        ck(ft(AB,w,X)==sm(mul(fa[t],fb[tuple((wi-ti)%3 for wi,ti in zip(w,t))]) for t in X))
print(f'{checks} exact rational/symbolic/cyclotomic assertions PASS')
