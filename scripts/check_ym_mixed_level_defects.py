#!/usr/bin/env python3
"""Exact finite stencil budgets, mixed-level joint moments and central Hessian.
Not continuous Wilson integration or an all-scale RG theorem.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
from random import Random
import sympy as s

checks=0
def check(ok):
    global checks
    assert ok
    checks+=1

# Nonnegative stencil comparison on a periodic dyadic root lattice.  This is
# a finite comparison of the proved row/column budgets, not the nonlinear Q map.
for N in (16,32,64):
    maxJ=N.bit_length()-3
    rows=[{x:F(1)} for x in range(N)]
    for j in range(1,maxJ+1):
        n=len(rows)
        new=[]
        for x in range(n//2):
            r={}
            for offset in (-1,0,1,2):
                for p,a in rows[(2*x+offset)%n].items():
                    r[p]=r.get(p,F(0))+a
            new.append(r)
        rows=new
        A=4**j
        check(all(sum(r.values())==A for r in rows))
        for p in range(N):
            check(sum(r.get(p,0)>0 for r in rows)<=4)
            check(sum(r.get(p,0) for r in rows)<=4*A)
        # mixed-level budget tested independently below; no assumption of
        # disjoint stencils at distinct scales.

# Choose rational A=4, allocate geometric weights 2^{-(J-j+1)}.
# Check the total column budget and minimum exponent scale for arbitrary
# overlapping root selections at different levels.
rng=Random(369)
for J in range(1,9):
    rhos=[F(1,2**(J-j+1)) for j in range(J+1)]
    check(sum(rhos)<=1)
    for j in range(J+1):
        check(rhos[j]/4**j>=F(1,2*4**J))
    for trial in range(60):
        for p in range(8):
            caps=[F(rng.randrange(0,17),16) for _ in rhos]
            check(sum(r*c for r,c in zip(rhos,caps))<=1)

# Weighted exponential bound from a joint moment assumption, exactly on
# finite Bernoulli variables, using dyadic rational weights via Holder's
# integer-powered form for the special weights 0, 1/2, 1.
for n in range(1,6):
    xs=list(product((0,1),repeat=n)); p=F(1,4)
    for mu in [{x:prod(p if b else 1-p for b in x) for x in xs},
               {x:(p if sum(x)==1 else 1-n*p if sum(x)==0 else F(0)) for x in xs}] if n*p<=1 else [{x:prod(p if b else 1-p for b in x) for x in xs}]:
        K=1+3*p
        for w in product((0,1,2),repeat=n):
            m=sum(mu[x]*2**sum(a*b for a,b in zip(w,x)) for x in xs)
            check(m*m<=K**sum(w))

# Exact centre Hessian on traceless Hermitian diagonal directions.  The
# noncommuting extension follows from the invariant trace of H^2.
t=s.symbols('t',real=True); c,d=s.symbols('c d',real=True)
for N in range(2,11):
    for k in range(1,N):
        diag=[rng.randrange(-4,5) for _ in range(N-1)]
        diag.append(-sum(diag))
        phi=sum(c*s.cos(t*a)-d*s.sin(t*a) for a in diag)/N
        check(s.diff(phi,t).subs(t,0)==0)
        check(s.expand(s.diff(phi,t,2).subs(t,0)+c*sum(a*a for a in diag)/N)==0)
        if N>=5 and k==1:
            check(s.cos(2*s.pi/N).is_positive)
# For radii r/4 and r/2 the quadratic upper/lower estimates separate.
check(F(1,4)*F(1,2)**2-F(3,4)*F(1,4)**2==F(1,64))
print(f'{checks} exact assertions PASS (stencil/weight budgets, finite moments, central Hessian)')
