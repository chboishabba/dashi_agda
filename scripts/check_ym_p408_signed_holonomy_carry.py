#!/usr/bin/env python3
"""Exact finite controls of signed holonomy insertion and quaternion carry.
Not continuous Wilson integration or physical spectral qualification.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(408)
checks=0
def ck(x):
    global checks
    assert x
    checks+=1
I=(1,0,0,0)
def neg(a):return tuple(-x for x in a)
def mul(a,b):
    w,x,y,z=a;v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
Q=[tuple(s*int(i==j) for j in range(4)) for i in range(4) for s in (1,-1)]
def section(a):return a if next(x for x in a if x)!=-1 else neg(a)
def carry(a,b):return int(mul(a,b)!=section(mul(a,b)))
R=tuple(q for q in Q if section(q)==q)
for a,b,c in product(R,repeat=3):
    ab=section(mul(a,b));bc=section(mul(b,c))
    ck((carry(a,b)+carry(ab,c))%2==(carry(b,c)+carry(a,bc))%2)
    ck(section(mul(ab,c))==section(mul(a,bc)))
for a,b in product(Q,repeat=2):
    sa,sb=section(a),section(b);sgn=(int(a!=sa)+int(b!=sb)+carry(sa,sb))%2
    z=section(mul(sa,sb));ck(mul(a,b)==(neg(z) if sgn else z))
# Three-axis cyclic action and its actual semidirect product, not C12.
def rho(a):w,x,y,z=a;return (w,z,x,y)
def act(k,a):
    for _ in range(k%3):a=rho(a)
    return a
def smul(a,b):return (mul(a[0],act(a[1],b[0])),(a[1]+b[1])%3)
G=list(product(Q,range(3)))
for a,b,c in product(G,repeat=3):ck(smul(smul(a,b),c)==smul(a,smul(b,c)))
i,j,k=R[1:];ck(mul(i,i)==neg(I));ck(mul(mul(mul(i,j),neg(i)),neg(j))==neg(I));ck(rho(i)==j)
x=(i,1);ck(smul(smul(x,x),x)==(neg(I),0));ck(smul((i,0),(I,1))!=smul((I,1),(i,0)))
# Finite insertion identity for a marked loop species, using exact
# truncated multiplicity weights and explicitly accounting for the tail.
# In this synthetic reference the insertion multiplier is bounded.
for _ in range(150):
    N=rng.randrange(2,12);w=[F(rng.randrange(1,12)) for n in range(N+1)];z=sum(w);p=[x/z for x in w]
    h=F(rng.randrange(-10,11),10);L=[h**n for n in range(N+1)]
    a=[(n+1)*p[n+1]/p[n] for n in range(N)]+[F(0)]
    delta=sum(p[n]*(1-L[n]) for n in range(N+1));M2=sum(p[n]*n*n for n in range(N+1))
    lhs=sum(p[n]*n*(1-L[n]) for n in range(N+1));rhs=sum(p[n]*a[n]*(1-h*L[n]) for n in range(N+1))
    ck(lhs==rhs);ck(lhs*lhs<=2*M2*delta)
    # Actual good-count lower bound (here n<N is the good set).
    g=sum(p[:-1]);a0=min(a[:-1]);
    if h<=0:
        ck(rhs>=a0*max(F(0),g-delta))
        if delta<g/2:ck(delta>=a0*a0*g*g/(8*M2))
    else:
        ck(delta>=(1-p[0])*(1-h))
print(f'{checks} exact rational/integer assertions PASS')
