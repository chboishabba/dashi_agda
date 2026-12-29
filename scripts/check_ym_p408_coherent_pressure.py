#!/usr/bin/env python3
"""Exact triple-copy receiver moments and coherent pressure controls.
Finite probability controls, not continuum Wilson or a mass-gap test.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(408)
checks=0
def ck(v):
    global checks
    assert v
    checks+=1
Z=[(Q(1),Q(0)),(Q(0),Q(1)),(Q(-1),Q(-1))]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1]
def sc(t,a):return t*a[0],t*a[1]
def norm(a):return a[0]**2-a[0]*a[1]+a[1]**2
def conj(a):return a[0]-a[1],-a[1]
def summ(a):
    v=(Q(0),Q(0))
    for x in a:v=add(v,x)
    return v
for _ in range(120):
    p=[Q(rng.randrange(1,10)) for i in range(4)];p=[x/sum(p) for x in p]
    D=[(Q(rng.randrange(-4,5)),Q(rng.randrange(-4,5))) for i in p]
    U=[Q(rng.randrange(0,8)) for i in p]
    d=summ(sc(w,x) for w,x in zip(p,D));u=sum(w*x for w,x in zip(p,U))
    D=[add(x,sc(-1,d)) for x in D];U=[x-u for x in U]
    vD=sum(w*norm(x) for w,x in zip(p,D));vU=sum(w*x*x for w,x in zip(p,U))
    m=sum(w*norm(x)*y*y for w,x,y in zip(p,D,U));c=summ(sc(w*y,x) for w,x,y in zip(p,D,U))
    acc=Q(0)
    for ix in product(range(4),repeat=3):
        a=summ(mul(Z[j],D[i]) for j,i in enumerate(ix));b=summ(sc(U[i],Z[j]) for j,i in enumerate(ix))
        acc+=p[ix[0]]*p[ix[1]]*p[ix[2]]*norm(a)*norm(b)
    ck(acc==3*m+6*vD*vU+3*norm(c));ck(acc<=12*max(map(norm,D))*vU)
# Exact pressure derivative identities at rational exponential-base tilts.
# Parameter s with weight b**(s U) for b in (0,1); derivative in t=-s log b.
for _ in range(120):
    w=[Q(rng.randrange(1,9)) for i in range(5)];u=[rng.randrange(0,9) for i in w];b=Q(2,3)
    def moments(k):
        z=[a*b**(k*x) for a,x in zip(w,u)];z=[a/sum(z) for a in z];m=sum(a*x for a,x in zip(z,u))
        return m,sum(a*(x-m)**2 for a,x in zip(z,u))
    ms=[moments(k) for k in range(5)]
    ck(all(x[1]>=0 for x in ms));ck(all(ms[k][0]>=ms[k+1][0] for k in range(4)))
    ck(sum(ms[k][0]-ms[k+1][0] for k in range(4))==ms[0][0]-ms[-1][0]);ck(ms[0][0]-ms[-1][0]<=ms[0][0])
# Same coherent scalar on each local label: original all-set upper moments
# and tiny individual scores do not force pointwise variance to be linear.
for N in (1,2,8,32,128,512):
    for beta in (2,8,32):
        mean=Q(N,2*beta);variance=Q(N*N,4*beta*beta)
        ck(variance==mean*mean)
        for k in (1,2,3,4):ck(Q(1,2*beta**k)<=Q(1,beta)**k)
print(f'{checks} exact rational assertions PASS')
