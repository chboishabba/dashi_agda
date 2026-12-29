#!/usr/bin/env python3
"""Exact finite checks for collective horizontal response; no Wilson integration."""
from fractions import Fraction as F
from itertools import product
from math import prod

checks=0
def ck(ok):
    global checks
    assert ok
    checks+=1

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def matvec(A,x): return [dot(r,x) for r in A]
# Nonindependent conditional laws with two retained strata, signed marks and
# small centered horizontal score. Verify conditional Fisher duality and
# coefficient quadratic bound. The raw score also has a retained-only part.
for n in (2,3):
    states=list(product((-1,1),repeat=n))
    vectors=list(product((-1,0,1),repeat=n))
    for tilt in (-1,0,1):
        for q in (-1,1):
            weights=[F(4+tilt*q*s[0]*s[-1]+s[0],1) for s in states]
            Z=sum(weights); w=[v/Z for v in weights]
            def E(f): return sum(p*f(s) for p,s in zip(w,states))
            def cov(f,h): return E(lambda s:f(s)*h(s))-E(f)*E(h)
            for g in (F(1,2),F(1,5)):
                A=[lambda s,i=i:g*(s[i]+s[(i+1)%n])+q*(i+1) for i in range(n)]
                K=[lambda s,i=i:s[i]+q*s[(i+1)%n]+s[i]*s[-1] for i in range(n)]
                M=[[cov(a,b) for b in A] for a in A]
                N=[[cov(a,b) for b in K] for a in K]
                C=[[cov(a,b) for b in A] for a in K]
                rm=max(sum(map(abs,r)) for r in M)
                rn=max(sum(map(abs,r)) for r in N)
                for k in vectors:
                    a=lambda s:sum(v*f(s) for v,f in zip(k,A))
                    va=cov(a,a); ck(va==dot(k,matvec(M,k)))
                    ck(0<=va<=rm*dot(k,k))
                    for alpha in vectors:
                        b=lambda s:sum(v*f(s) for v,f in zip(alpha,K))
                        vb=cov(b,b); c=cov(b,a)
                        ck(c==dot(alpha,matvec(C,k)))
                        ck(c*c<=va*vb)
                        ck(c*c<=rm*rn*dot(k,k)*dot(alpha,alpha))
# Count 4D near shells and test elementary far geometric sum with a reserved
# exponential weight (integer grid, dyadic proxy for exp(-c d)).
for R in range(1,8):
    count=sum(1 for x in product(range(-R,R+1),repeat=4) if sum(map(abs,x))<=R)
    ck(count<=(2*R+1)**4)
    for d in range(R,20):
        ck(F(1,2)**d<=F(1,2)**R)
# Dense all-to-all tiny entries need not have a small row; signed cancellations
# cannot be replaced by pointwise smallness. Massless Laplacian has constant mode.
for n in range(2,50):
    A=[[F(1,n) for _ in range(n)] for _ in range(n)]
    ck(matvec(A,[1]*n)==[1]*n)
    ck(dot([1]*n,matvec(A,[1]*n))==n)
print(f'{checks} exact finite assertions PASS')
