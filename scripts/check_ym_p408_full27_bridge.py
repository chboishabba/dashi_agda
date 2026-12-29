#!/usr/bin/env python3
"""Exact finite cubic-frame and closed three-arc checks; not Wilson simulation."""
from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(408)
checks=0
def ck(v):
    global checks
    assert v
    checks+=1
z=((1,0),(0,1),(-1,-1));zero=(0,0)
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sc(t,a):return (t*a[0],t*a[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1])
def conj(a):return (a[0]-a[1],-a[1])
def sm(vals):
    a=zero
    for v in vals:a=add(a,v)
    return a
def norm(a):return a[0]**2-a[0]*a[1]+a[1]**2
frames=list(product(range(3),repeat=3));diag=[a for a in frames if a[0]==a[1]==a[2]];punct=[a for a in frames if a not in diag]
ck(len(frames)==27 and len(diag)==3 and len(punct)==24)
ck(sm(z[sum(a)%3] for a in frames)==zero);ck(sc(Q(1,24),sm(z[sum(a)%3] for a in punct))==(Q(-1,8),0))
for r in frames:
    t,x,y=r[0],(r[1]-r[0])%3,(r[2]-r[1])%3
    ck(r==(t,(t+x)%3,(t+x+y)%3));ck(sum(r)%3==(2*x+y)%3)
    ck((r in diag)==(x==y==0))
    ck(sum(r)%3==sum((r[1],r[2],r[0]))%3)
# Actual finite scalar arc weights, not estimates of Wilson slab coefficients.
for _ in range(300):
    p=[]
    for i in range(3):
        v=[Q(rng.randrange(1,30)) for j in range(3)];p.append([a/sum(v) for a in v])
    a,b,c=p
    A,B,C=[sm(sc(v[j],z[j]) for j in range(3)) for v in p]
    D=sum(a[x]*b[y]*c[(-x-y)%3] for x,y in product(range(3),repeat=2))
    N=sm(sc(a[x]*b[y]*c[(-x-y)%3],z[(2*x+y)%3]) for x,y in product(range(3),repeat=2))
    n27=sm(sc(a[(s-r)%3]*b[(t-s)%3]*c[(r-t)%3],z[(r+s+t)%3]) for r,s,t in frames)
    S=sm([mul(conj(A),B),mul(conj(B),C),mul(conj(C),A)])
    ck(n27==sc(3,N));ck(sc(3,N)==S)
    v=mul(mul(A,B),C);ck(3*D==1+2*v[0]-v[1])
    ck(2*S[0]-S[1]==norm(sm([A,B,C]))-norm(A)-norm(B)-norm(C))
    # Imaginary coordinate is signed oriented area in Eisenstein basis.
    ck(S[1]==A[0]*B[1]-A[1]*B[0]+B[0]*C[1]-B[1]*C[0]+C[0]*A[1]-C[1]*A[0])
    mass=a[0]*b[0]*c[0];punctN=add(N,(-mass,0));ck(add(punctN,(mass,0))==N)
    ck(norm(N)<=D*D)
    # All equal cyclic coordinate phases: two independent arc pair factors survive.
    ck(sc(3,sm(sc(a[x]*b[y]*c[(-x-y)%3],z[(-2*x-y)%3]) for x,y in product(range(3),repeat=2)))==conj(S))
# Exact physical transfer gluing normalization for finite PSD spectra.
for _ in range(100):
    l=[Q(1)]+[Q(rng.randrange(0,10),10) for k in range(5)];L=rng.randrange(2,6)
    Z=sum(x**L for x in l);Z3=sum(x**(3*L) for x in l)
    m=Z**3/(Z**3+2*Z3);ck(Q(1,3)<=m<=1)
print(f'{checks} exact rational assertions PASS')
