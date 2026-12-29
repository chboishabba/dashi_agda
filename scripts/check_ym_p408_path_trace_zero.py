#!/usr/bin/env python3
"""Exact finite controls of closed-path score and trace tangent.
Not continuous Wilson integration or physical gap verification.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
import sympy as s
rng=Random(408)
checks=0
def ck(x):
    global checks
    assert x
    checks+=1
# Closed path with actual positive edge weights, real edge insertion score.
K=[[Q(2),Q(1)],[Q(1),Q(3)]]
score=[[Q(1),Q(-2)],[Q(3),Q(4)]]
for m in (3,4,6):
    paths=list(product(range(2),repeat=m)); w={p:Q(1) for p in paths}; U={}
    for p in paths:
        U[p]=sum(score[p[j]][p[(j+1)%m]] for j in range(m))
        for j in range(m):w[p]*=K[p[j]][p[(j+1)%m]]
    Z=sum(w.values()); mu={p:w[p]/Z for p in paths}
    for r in range(1,m):
        # Retain both endpoint coordinates; conditional score equals sum of
        # actual arc tangent divided by actual arc mass, including return.
        A=s.Matrix(K); B=s.Matrix([[K[i][j]*score[i][j] for j in range(2)] for i in range(2)])
        def tangent(n):return sum((A**j*B*A**(n-1-j) for j in range(n)),s.zeros(2))
        M={}
        for x,y in product(range(2),repeat=2):
            S=[p for p in paths if p[0]==x and p[r]==y]
            M[x,y]=sum(mu[p]*U[p] for p in S)/sum(mu[p] for p in S)
            ck(M[x,y]==tangent(r)[x,y]/(A**r)[x,y]+tangent(m-r)[y,x]/(A**(m-r))[y,x])
        ck(sum(mu[p]*(U[p]-M[p[0],p[r]]) for p in paths)==0)
        for x,y in product(range(2),repeat=2):ck(sum(mu[p]*(U[p]-M[x,y]) for p in paths if (p[0],p[r])==(x,y))==0)
# Repeated transfer derivative decomposes into resonant zero plus boundary commutator.
for _ in range(60):
    l=[Q(1),Q(rng.randrange(1,8),8),Q(rng.randrange(1,8),8),Q(0)]
    if rng.randrange(2):l[2]=l[1]
    P=s.diag(*l);A=s.Matrix(4,4,lambda i,j:Q(rng.randrange(-4,5),7))
    Z=s.Matrix(4,4,lambda i,j:A[i,j] if l[i]==l[j] else 0)
    X=s.Matrix(4,4,lambda i,j:0 if l[i]==l[j] else A[i,j]/(l[j]-l[i]))
    ck(A==Z+X*P-P*X);ck(P*Z==Z*P)
    def der(n):return sum((P**j*A*P**(n-1-j) for j in range(n)),s.zeros(4))
    for n in (1,2,3,5):ck(der(n)==n*P**(n-1)*Z+X*P**n-P**n*X)
    B,C,dB,dC=[s.Matrix(4,4,lambda i,j:Q(rng.randrange(-3,4),5)) for k in range(4)]
    r,t=2,3
    raw=s.trace(dB*P**r*C*P**t+B*der(r)*C*P**t+B*P**r*dC*P**t+B*P**r*C*der(t))
    cov=s.trace((dB-X*B+B*X)*P**r*C*P**t+B*P**r*(dC-X*C+C*X)*P**t+B*r*P**(r-1)*Z*C*P**t+B*P**r*C*t*P**(t-1)*Z)
    ck(raw==cov)
    ck(s.trace(der(6))==6*s.trace(P**5*Z))
# Nonuniform insertion scores: preserve the seam difference of frame lifts.
for _ in range(30):
    l=[Q(1),Q(1,2),Q(1,2),Q(0)]; P=s.diag(*l); n=5
    A=[s.Matrix(4,4,lambda i,j:Q(rng.randrange(-5,6),7)) for k in range(n)]
    Z=[s.Matrix(4,4,lambda i,j:a[i,j] if l[i]==l[j] else 0) for a in A]
    X=[s.Matrix(4,4,lambda i,j:0 if l[i]==l[j] else a[i,j]/(l[j]-l[i])) for a in A]
    raw=sum((P**j*A[j]*P**(n-1-j) for j in range(n)),s.zeros(4))
    bulk=sum((P**j*Z[j]*P**(n-1-j) for j in range(n)),s.zeros(4))
    seam=sum((P**j*(X[j]-X[j-1])*P**(n-j) for j in range(1,n)),s.zeros(4))
    ck(raw==bulk+X[0]*P**n-P**n*X[-1]+seam)
# Exact cyclic three-point wave of score insertion positions, retain q=0.
w=s.symbols('w');poly=w*w+w+1
for m in (3,6,9):
    for a,b in product((Q(0),Q(1,3),Q(2,3),Q(1)),repeat=2):
        for q in (0,1,2):
            z=s.rem(sum(w**((q*j)%3)*a**j*b**(m-1-j) for j in range(m)),poly,w)
            ck(s.rem((b-w**q*a)*z-(b**m-a**m),poly,w)==0)
            if a==b:ck(z==(m*a**(m-1) if q==0 else 0))
print(f'{checks} exact rational/cyclotomic assertions PASS')
