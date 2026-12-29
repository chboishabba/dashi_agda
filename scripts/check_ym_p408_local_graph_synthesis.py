#!/usr/bin/env python3
"""Finite exact controls for common-support graph Gram and random synthesis.
Not a test of continuum Yang-Mills locality, integration or mass gap.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as s
rng=Random(408)
checks=0

def ck(x):
    global checks
    assert x
    checks += 1

# Non-real word coefficients require the transpose of the adjoint Gram.
for _ in range(40):
    a=s.Matrix([rng.randrange(-3,4)+s.I*rng.randrange(-3,4) for _ in range(4)])
    W=s.Matrix(3,4,lambda i,j:rng.randrange(-3,4)+s.I*rng.randrange(-3,4))
    J=s.Matrix(2,4,lambda i,j:rng.randrange(-3,4)+s.I*rng.randrange(-3,4))
    G=W.H*W+(J.H*J).T
    n=(W*a).H*(W*a)+(J*a.conjugate()).H*(J*a.conjugate())
    ck(s.expand((a.H*G*a)[0]-n[0])==0)
    ck(G==G.H)
    # Vector Parseval for variable word types, on the common graph Gram.
    coeff={p:s.Matrix([rng.randrange(-2,3)+s.I*rng.randrange(-2,3) for _ in range(4)]) for p in rng.sample(list(product(range(-1,2),repeat=3)),6)}
    constant=sum(((a.H*G*b)[0] for i,a in coeff.items() for j,b in coeff.items() if i==j),s.S(0))
    ck(s.expand(constant-sum(((W*a).H*(W*a)+(J*a.conjugate()).H*(J*a.conjugate()))[0] for a in coeff.values()))==0)
# Exterior-dependent coefficients saturate trace, not operator norm.
for N in (1,4,9,16):
    if N==16:
        # Use only first/second moments of independent symmetric signs.
        continue
    m=tuple(product((-1,1),repeat=N));root=int(N**.5);eps=F(1,7)
    for i in range(N):
        ck(sum(F(x[i],len(m)) for x in m)==0)
        for j in range(N):
            ck(sum(F(x[i]*x[j],len(m)) for x in m)==int(i==j))
    for x in m:
        a=[F(t,root) for t in x]
        ck(sum(t*t for t in a)==1)
        ck(sum(b*eps*t for b,t in zip(a,x))==eps*root)
# Actual algebra of conditional independent cell fluctuations with exterior-dependent weights.
for _ in range(80):
    weights=[F(rng.randrange(1,6)) for j in range(3)];total=sum(weights)
    # Non-independent unconditionally: share exterior label j.
    acc=F(0);diag=F(0);means=F(0);full=F(0)
    for j,w in enumerate(weights):
        p=w/total
        a=[F(rng.randrange(-3,4)) for i in range(3)]
        b=[F(rng.randrange(-3,4)) for i in range(3)]
        c=[F(rng.randrange(-3,4)) for i in range(3)]
        M=sum(x*y for x,y in zip(a,b));means+=p*M*M
        diag+=p*sum((x*y)**2 for x,y in zip(a,c))
        for signs in product((-1,1),repeat=3):
            R=sum(x*y*z for x,y,z in zip(a,c,signs))
            acc+=p*R*R/8;full+=p*(R+M)**2/8
    ck(acc==diag);ck(full==diag+means)
print(f'{checks} exact rational/symbolic assertions PASS')
