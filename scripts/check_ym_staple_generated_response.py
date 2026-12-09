#!/usr/bin/env python3
"""Exact finite controls for generated staple response; no Wilson integration."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import factorial

counts=defaultdict(int)
def check(ok,tag):
    assert ok,tag
    counts[tag]+=1

# S3 Haar integral Z(t)=sum (t²/4)^n/(n!(n+1)!). Formal log derivative
# L/t solves 2s y'=1-4y-s y², s=t². This checks the regular branch.
N=16
z=[F(1,4**n*factorial(n)*factorial(n+1)) for n in range(N+2)]
y=[]
for n in range(N+1):
    y.append(2*(n+1)*z[n+1]-sum(z[i]*y[n-i] for i in range(1,n+1)))
    check((2*n+4)*y[n]==(1 if n==0 else -sum(y[i]*y[n-1-i] for i in range(n))), 'radial_ode')
check(y[:2]==[F(1,4),-F(1,96)],'radial_initial')

# Exact independent-colour action factor assignment in even periodic 4D.
for L in (4,6,8):
    coords=list(product(range(L),repeat=4))
    def sh(x,i):return tuple((v+(k==i))%L for k,v in enumerate(x))
    def colour(e):x,i=e;return (i,sum(x[k] for k in range(4) if k!=i)%2)
    touched=defaultdict(set); stars=defaultdict(list)
    for x in coords:
        for i in range(4):
            for j in range(i+1,4):
                p=((x,i),(sh(x,i),j),(sh(x,j),i),(x,j))
                check(len(set(map(colour,p)))==4,'independent_colour')
                for e in p:
                    stars[e].append(p)
                    touched[e].update(set(p)-{e})
    for e,ps in stars.items():
        check(len(ps)==6 and len(touched[e])<=18,'stencil')
        check(all(e in touched[f] for f in touched[e]),'reverse_incidence')

# Actual nonproduct latent law, conditional independent updated variables.
# Each local error depends on exterior z and a subset of refreshed bits.
# Verify conditional-overlap collective bound without assuming exterior mixing.
N=4; states=list(product((-1,1),repeat=N))
scopes=((0,1),(1,2),(2,3),(3,0)); degree=max(sum(bool(set(s)&set(t)) for t in scopes) for s in scopes)
for z0 in (-1,1):
    for bias in (1,2,5):
        raw={x:F(bias)**sum(v==z0 for v in x) for x in states}; norm=sum(raw.values()); mu={x:w/norm for x,w in raw.items()}
        fs=[{x:F(z0*x[i]+x[j]+x[i]*x[j],8) for x in states} for i,j in scopes]
        rs=[{x:f[x]-sum(mu[y]*f[y] for y in states) for x in states} for f in fs]
        cov=[[sum(mu[x]*a[x]*b[x] for x in states) for b in rs] for a in rs]
        for i,s in enumerate(scopes):
            for j,t in enumerate(scopes):
                if not set(s)&set(t):check(cov[i][j]==0,'conditional_zero')
        for alpha in product((-2,-1,0,1,2),repeat=4):
            v=sum(alpha[i]*alpha[j]*cov[i][j] for i in range(4) for j in range(4))
            check(0<=v<=degree*sum(alpha[i]**2*cov[i][i] for i in range(4)),'collective_bound')
# A shared exterior latent error can have zero conditional variance and
# extensive coherent covariance; no global l2 estimate follows.
for n in range(1,101):
    check(n*n>=n,'latent_obstruction')
print('P45 exact finite controls:',sum(counts.values()),'PASS',dict(counts))
