#!/usr/bin/env python3
"""Finite square-free quaternion jet controls, not a compact Haar integral."""
from fractions import Fraction as F
from random import Random
from itertools import combinations

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

zero = (F(0),)*4
one = (F(1),F(0),F(0),F(0))

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(a,k): return tuple(k*x for x in a)
def conj(a): return (a[0],-a[1],-a[2],-a[3])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mul(a,b):
    w,x,y,z = a; p,q,r,s = b
    return (w*p-x*q-y*r-z*s,w*q+x*p+y*s-z*r,w*r-x*s+y*p+z*q,w*s+x*r-y*q+z*p)

def prod(a,b):
    out = {}
    for i,x in a.items():
        for j,y in b.items():
            if not i&j:
                out[i|j] = add(out.get(i|j,zero),mul(x,y))
    return out

def inv(a): return {i:conj(v) for i,v in a.items()}
def coefficient(a,i): return a.get(i,zero)

def loop_chords(base, generators, words, g):
    links=[]
    for u,gs in zip(base,generators):
        p={0:u}
        for k,K in gs:
            p=prod({0:one,1<<k:scale(K,g)},p)
        links.append(p)
    out=[]
    for w in words:
        p={0:one}
        for e,sgn in w:
            p=prod(p,links[e] if sgn==1 else inv(links[e]))
        p[0]=add(p[0],scale(one,-1))
        out.append(p)
    return out

def pair(H,x,y):
    return sum(H[i][j]*dot(a,b) for i,a in enumerate(x) for j,b in enumerate(y))

def action_coeff(H,Y,mask):
    total=F(0)
    sub=mask
    while True:
        total+=pair(H,[coefficient(y,sub) for y in Y],[coefficient(y,mask^sub) for y in Y])/2
        if sub==0: break
        sub=(sub-1)&mask
    return total

rng=Random(9809)
axes=[tuple(F(s if j==i else 0) for j in range(4)) for i in range(4) for s in (-1,1)]
H=[[F(int(i==j))-F(1,6) for j in range(5)] for i in range(5)]
for _ in range(100):
    base=[rng.choice(axes) for _ in range(6)]
    gs=[[(k,rng.choice(axes[2:])) for k in range(4) if rng.randrange(3)==0] for e in base]
    words=[[(rng.randrange(6),rng.choice((-1,1))) for _ in range(6)] for _ in range(5)]
    g=F(1,rng.randrange(2,9)); beta=1/g**2
    Y=loop_chords(base,gs,words,g)
    Z=loop_chords(base,gs,words,F(1))
    for mask in range(16):
        for y,z in zip(Y,Z):
            check(coefficient(y,mask)==scale(coefficient(z,mask),g**mask.bit_count()))
        check(action_coeff(H,Y,mask)==g**mask.bit_count()*action_coeff(H,Z,mask))
    for i,j in combinations(range(4),2):
        u,v=1<<i,1<<j
        grad=pair(H,[coefficient(z,u) for z in Z],[coefficient(z,v) for z in Z])
        curved=pair(H,[coefficient(z,0) for z in Z],[coefficient(z,u|v) for z in Z])
        check(beta*action_coeff(H,Y,u|v)==grad+curved)
    for i in range(4):
        direction=[coefficient(z,1<<i) for z in Z]
        check(pair(H,direction,direction)>=0)

# Exact regular/rough exponent arithmetic after squaring the envelopes.
for b in range(1,20):
    beta=b*b
    for L in range(1,beta+1):
        for r in range(3):
            # beta^(2-r) * (L/beta)^(3-r) = beta^-1 L^(3-r)
            check(F(beta)**(2-r)*F(L,beta)**(3-r)==F(L**(3-r),beta))
    for r in range(1,13):
        # On L>=beta the squared rough cap L^r is at most beta^-1 L^(r+1).
        for L in (beta,beta+1,2*beta,4*beta):
            check(L**r<=F(L**(r+1),beta))
        if r>=3: check(F(beta)**(2-r)<=F(1,beta))
print(f'{checks} exact assertions PASS')
