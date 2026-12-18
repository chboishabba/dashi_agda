#!/usr/bin/env python3
"""Exact finite controls for debiased SU2 Gram and conditional block ANOVA.
No continuous Wilson integration or physical mass-gap verification.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
rng=Random(408)
checks=0

def ck(v):
    global checks
    assert v
    checks+=1

def outer(v):return tuple(tuple(x*y for y in v) for x in v)
def add(A,B):return tuple(tuple(a+b for a,b in zip(x,y)) for x,y in zip(A,B))
def sc(c,A):return tuple(tuple(c*x for x in row) for row in A)
I=outer((1,0,0));I=tuple(tuple(F(i==j) for j in range(3)) for i in range(3));Z=sc(0,I)
def tr(A):return sum(A[i][i] for i in range(3))
def bil(A,B):return tr(A)*tr(B)-sum(A[i][j]*B[j][i] for i in range(3) for j in range(3))
def e2(A):return bil(A,A)/2
def sm(mats):
    A=Z
    for B in mats:A=add(A,B)
    return A
# literal cyclic spatial plaquettes, positive private edge on second axis
# any common plaquette must have bases agreeing off the two directions.
anchors=list(product(range(0,12,4),repeat=4));edges=[]
for x in anchors:
    for i,j in ((1,2),(2,3),(3,1)):
        b=tuple(v+(k==i) for k,v in enumerate(x));edges.append((b,j))
for (x,i),(y,j) in combinations(edges,2):
    if i!=j:ck(any(x[k]!=y[k] for k in range(4) if k not in (i,j)) or sum(abs(a-b) for a,b in zip(x,y))>2)
    else:ck(sum(abs(a-b) for a,b in zip(x,y))!=1)
# independent finite synthetic quaternion second-moment fixtures
# mixture of coordinate unit sphere +/- points and +/- n, exactly realizes
# E qq^T=t I_4+b nn^T with b=1-4t, not the actual continuous Haar tilt.
for _ in range(32):
    N=3; beta=F(rng.randrange(1,9)); w=[F(rng.randrange(1,5)) for i in range(N)];w=[a/sum(w) for a in w]
    laws=[];means=[];expected=Z
    for i in range(N):
        x=[F(rng.randrange(-3,4),5) for k in range(3)];r=sum(a*a for a in x);n=[(1-r)/(1+r)]+[2*a/(1+r) for a in x]
        t=F(rng.randrange(0,5),20);b=1-4*t
        law=[]
        for k in range(4):
            v=tuple(F(k==j) for j in (1,2,3));law.append((t,sc(beta,add(outer(v),sc(-t,I)))))
        law.append((b,sc(beta,add(outer(n[1:]),sc(-t,I)))))
        S=sc(beta*b,outer(n[1:]));ck(sm(sc(p,A) for p,A in law)==S);ck(e2(S)==0);laws.append(law);means.append(S)
    total=sm(sc(wi,S) for wi,S in zip(w,means));mean=F(0);second=F(0);linear=F(0);quad=F(0);cross=F(0)
    for outcome in product(*laws):
        p=F(1);B=[]
        for q,A in outcome:p*=q;B.append(A)
        J=e2(sm(sc(wi,A) for wi,A in zip(w,B)))-sum(wi**2*e2(A) for wi,A in zip(w,B))
        ck(J==sum(w[i]*w[j]*bil(B[i],B[j]) for i,j in combinations(range(N),2)))
        xi=[add(A,sc(-1,S)) for A,S in zip(B,means)]
        L=sum(w[i]*bil(xi[i],add(total,sc(-w[i],means[i]))) for i in range(N))
        H=sum(w[i]*w[j]*bil(xi[i],xi[j]) for i,j in combinations(range(N),2))
        ck(J==e2(total)+L+H)
        mean+=p*J;second+=p*(J-e2(total))**2;linear+=p*L**2;quad+=p*H**2;cross+=p*L*H
    ck(mean==e2(total));ck(cross==0);ck(second==linear+quad)
# exact union Gram mixed residual, including rank-one children
for _ in range(100):
    S=[outer(tuple(F(rng.randrange(-4,5),3) for i in range(3))) for j in range(3)]
    ck(e2(sm(S))==sum(e2(A) for A in S)+sum(bil(A,B) for A,B in combinations(S,2)))
    ck(all(bil(A,B)>=0 for A,B in combinations(S,2)))
# Haar independent quaternion imaginary second moment: trace 3/4, tr pair 3/16.
H=sc(F(1,4),I);ck(bil(H,H)==F(3,8));ck(3*bil(H,H)==F(9,8))
print(f'{checks} exact rational assertions PASS')
