#!/usr/bin/env python3
"""Exact finite controls for P.44; not spherical or Wilson integration."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

checks=0
def check(x):
    global checks
    assert x
    checks+=1
rng=Random(369)
# Orthogonal product modes and exact weighted Poisson costs.
for n in range(1,8):
    masks=list(range(1,1<<n))
    for _ in range(30):
        beta=F(rng.randrange(2,30)); rates=[F(1, beta) if rng.randrange(2) else F(1) for i in range(n)]
        coeff=[F(rng.randrange(-5,6),3) for s in masks]
        energy=cost=bad=F(0)
        for s,c in zip(masks,coeff):
            ids=[i for i in range(n) if s>>i&1]; lam=sum(rates[i] for i in ids)
            u=c/lam; check(lam*u==c)
            energy+=c*c; cost+=lam*u*u
            if all(rates[i]<1 for i in ids) and len(ids)<beta:
                bad+=c*c; check(1/lam<=beta)
            else: check(lam>=1)
        check(cost<=energy+beta*bad)
# Product ANOVA projections under nonuniform independent probability.
for _ in range(40):
    n=4; xs=list(product((0,1),repeat=n)); p=[F(rng.randrange(1,10),10) for i in range(n)]
    w=[__import__('math').prod(p[i] if x[i] else 1-p[i] for i in range(n)) for x in xs]
    f=[F(rng.randrange(-6,7)) for x in xs]
    def ip(a,b): return sum(z*x*y for z,x,y in zip(w,a,b))
    def project(f,s):
        return [sum(w[j]*f[j] for j,y in enumerate(xs) if all(x[i]==y[i] for i in s))/sum(w[j] for j,y in enumerate(xs) if all(x[i]==y[i] for i in s)) for x in xs]
    terms={}
    for k in range(n+1):
        for s in combinations(range(n),k):
            h=project(f,s)
            terms[s]=[a-sum(terms[t][j] for t in terms if set(t)<set(s)) for j,a in enumerate(h)]
    check([sum(a[j] for a in terms.values()) for j in range(len(xs))]==f)
    for s,t in combinations(terms,2): check(ip(terms[s],terms[t])==0)
    bad={i for i in range(n) if rng.randrange(2)}
    b=[a-c for a,c in zip(project(f,bad),terms[()])]
    check(ip(b,b)==sum(ip(v,v) for s,v in terms.items() if s and set(s)<=bad))
# Positive contraction energy telescoping and low-band drift scalar control.
for _ in range(100):
    x=F(rng.randrange(-8,9),3); start=x; total=F(0); inc=[]
    eps=F(1,20)
    for j in range(12):
        q=F(rng.randrange(0,3),20); check(0<=q<=2*eps)
        y=(1-q)*x; e=q*x*x
        check(x*x-y*y>=e); total+=e; inc.append(q*x); x=y
    check(total<=start*start); check(sum(inc)==start-x)
    check((start-x)**2<=24*eps*start*start)
# Exact finite periodic marked-kernel cancellation for fibre-centered marks.
for _ in range(80):
    P=[[F(rng.randrange(1,7),8) for j in range(3)] for i in range(3)]
    for a,b in product(range(3),repeat=2):
        w=[P[a][x]*P[x][b] for x in range(3)]; z=sum(w)
        m=[F(rng.randrange(-5,6)) for x in range(3)]
        mean=sum(w[x]*m[x] for x in range(3))/z
        check(sum(w[x]*(m[x]-mean) for x in range(3))==0)
        check(sum(w[x]*m[x] for x in range(3))==z*mean)
print(f'{checks} exact assertions PASS')
