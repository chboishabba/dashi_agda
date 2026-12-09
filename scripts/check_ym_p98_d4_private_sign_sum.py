#!/usr/bin/env python3
"""Exact private-cycle star sign summation and normalized chirality controls.
No physical Yang-Mills correlation or mass-gap test.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from math import prod
rng=Random(408)
checks=0

def ck(x):
    global checks
    assert x
    checks+=1

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(t,a):return tuple(t*x for x in a)
def conj(a):return (a[0],)+sc(-1,a[1:])
def qm(a,b):return (a[0]*b[0]-dot(a[1:],b[1:]),)+add(add(sc(a[0],b[1:]),sc(b[0],a[1:])),cross(a[1:],b[1:]))
def unit():
    v=tuple(F(rng.randrange(-4,5),5) for i in range(3));q=dot(v,v)
    return ((1-q)/(1+q),)+sc(2/(1+q),v)
E=list(combinations(range(4),2)); S=list(product((-1,1),repeat=4))
tri=[tuple(E.index(e) for e in combinations(v,2)) for v in combinations(range(4),3)]
quad=[tuple(i for i in range(6) if i not in pair) for pair in [(0,5),(1,4),(2,3)]]
# All even subgraphs of K4, with each antipodal pair sign summed exactly.
even=[]
for bits in product((0,1),repeat=6):
    I=tuple(i for i,b in enumerate(bits) if b)
    if all(sum(a in E[i] for i in I)%2==0 for a in range(4)):even.append(I)
ck(set(even)==set([()]+tri+quad))
for _ in range(128):
    # Positive rational exponential bases for the six arbitrary Ising bonds.
    x=[F(rng.randrange(1,10),rng.randrange(1,10)) for _ in E]
    t=[(y-1/y)/(y+1/y) for y in x]
    C=prod((y+1/y)/2 for y in x)
    A=1+sum(prod(t[i] for i in I) for I in quad)
    B=sum(prod(t[i] for i in I) for I in tri)
    plus=sum(prod(x[i]**(eps[a]*eps[b]) for i,(a,b) in enumerate(E)) for eps in S)/16
    minus=sum(prod(x[i]**(-eps[a]*eps[b]) for i,(a,b) in enumerate(E)) for eps in S)/16
    ck(plus==C*(A+B));ck(minus==C*(A-B));ck(A>abs(B))
    ck((plus-minus)/(plus+minus)==B/A)
    # Arbitrary positive exterior sign weights and a signed mark on the two chiralities.
    k0,k1=F(rng.randrange(1,10)),F(rng.randrange(1,10))
    o0,o1=F(rng.randrange(-5,6)),F(rng.randrange(-5,6))
    p=k0/(k0+k1);r=B/A
    m=p*o0+(1-p)*o1; h=2*p-1
    cov=p*o0-(1-p)*o1-m*h
    full=(k0*plus*o0+k1*minus*o1)/(k0*plus+k1*minus)
    ck(full==m+r*cov/(1+r*h))
    # Reversal and reweighting do not force a sign on a general marked correction.
    ck((full-m)*(1+r*h)==r*cov)
for _ in range(48):
    q=[[unit(),unit()] for a in range(4)];v=[unit() for e in E]
    m=[sc(F(1,2),add(*p)) for p in q];d=[sc(F(1,2),add(p[0],sc(-1,p[1]))) for p in q]
    for a in range(4):ck(dot(m[a],d[a])==0 and dot(m[a],m[a])+dot(d[a],d[a])==1)
    # Direct 24 original quaternion products versus the pair decomposition.
    for eps in S:
        for i,(a,b) in enumerate(E):
            s,u=v[i][0],v[i][1:]
            actual=sum(qm(qm(q[a][j if eps[a]==1 else 1-j],(s,)+sc((-1)**(j+k),u)),conj(q[b][k if eps[b]==1 else 1-k]))[0] for j,k in product(range(2),repeat=2))
            expected=4*s*dot(m[a],m[b])+4*eps[a]*eps[b]*qm(qm(d[a],(F(0),)+u),conj(d[b]))[0]
            ck(actual==expected)
print(f'{checks} exact rational assertions PASS')
# Arbitrary actual star transports, including all mixed linear cycles.
# Fourier transform each 2-by-2 quaternion array.  Sign averaging is on
# the four *integrated arm pairs*, not the retained physical replica phases.
for _ in range(24):
    q=[[unit(),unit()] for a in range(4)]
    W=[[[unit() for k in range(2)] for j in range(2)] for e in E]
    m=[sc(F(1,2),add(*p)) for p in q];d=[sc(F(1,2),add(p[0],sc(-1,p[1]))) for p in q]
    v=list(zip(m,d));Vhat=[]
    for w in W:
        Vhat.append([[tuple(sum((-1)**(i*j+l*k)*w[j][k][c] for j,k in product(range(2),repeat=2))/4 for c in range(4)) for l in range(2)] for i in range(2)])
    for eps in S:
        for e,(a,b) in enumerate(E):
            original=sum(qm(qm(add(m[a],sc((-1)**j*eps[a],d[a])),W[e][j][k]),conj(add(m[b],sc((-1)**k*eps[b],d[b]))))[0] for j,k in product(range(2),repeat=2))
            reconstructed=4*sum(eps[a]**i*eps[b]**l*qm(qm(v[a][i],Vhat[e][i][l]),conj(v[b][l]))[0] for i,l in product(range(2),repeat=2))
            ck(original==reconstructed)
# Four fields represented by bonds to a fixed ghost vertex.
E5=E+[(a,4) for a in range(4)]
by_mask={u:[] for u in product((0,1),repeat=4)}
for bits in product((0,1),repeat=10):
    I=tuple(i for i,b in enumerate(bits) if b)
    mask=tuple(sum(a in E5[i] for i in I)%2 for a in range(4))
    by_mask[mask].append(I)
ck(all(len(x)==64 for x in by_mask.values()))
for _ in range(24):
    x=[F(rng.randrange(1,10),rng.randrange(1,10)) for i in E5]
    t=[(y-1/y)/(y+1/y) for y in x];C=prod((y+1/y)/2 for y in x)
    for u,inventory in by_mask.items():
        a=sum(prod(eps[j]**u[j] for j in range(4))*prod(x[i]**((eps+(1,))[j]*(eps+(1,))[k]) for i,(j,k) in enumerate(E5)) for eps in S)/16
        b=C*sum(prod(t[i] for i in I) for I in inventory)
        ck(a==b)
print(f'{checks} total exact rational assertions PASS')
