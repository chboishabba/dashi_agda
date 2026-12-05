#!/usr/bin/env python3
"""Exact total-degree test transport and twirled conditional spectral split."""
from fractions import Fraction as Q
from itertools import product
from math import prod, comb, factorial
from random import Random
import sympy as s


def choose(t,k):
    return prod(t-j for j in range(k))/Q(factorial(k))


def indices(d,m):
    if d==0:
        yield ()
    else:
        for k in range(m):
            for tail in indices(d-1,m-k):
                yield (k,)+tail


def newton_weights(t,m):
    out={}
    for alpha in indices(len(t),m):
        b=prod(choose(x,k) for x,k in zip(t,alpha))
        for v in product(*(range(k+1) for k in alpha)):
            c=b*prod(comb(k,j)*(-1)**(k-j) for k,j in zip(alpha,v))
            out[v]=out.get(v,Q(0))+c
    return out

checks=0
rng=Random(369)
for n in (1,2,3):
    d=2*n
    for m in range(1,6):
        t=tuple(Q(rng.randrange(-10,11),5) for _ in range(d))
        w=newton_weights(t,m)
        for alpha in indices(d,m):
            assert sum(c*prod(x**k for x,k in zip(v,alpha)) for v,c in w.items())==prod(x**k for x,k in zip(t,alpha));checks+=1
        assert sum(map(abs,w.values()))<=4**(m+d);checks+=1
# Spatial C6 toy field, orbit-twirled block projection under invariant law.
# Exact matrices in site basis and cyclotomic Fourier polynomials.
N=6
states=list(product((-1,1),repeat=N))
weights=[Q(2**sum(x[i]==x[(i+1)%N] for i in range(N))) for x in states]
z=sum(weights); weights=[w/z for w in weights]
means=[sum(w*x[i] for w,x in zip(weights,states)) for i in range(N)]
fine=[[sum(w*(x[i]-means[i])*(x[j]-means[j]) for w,x in zip(weights,states)) for j in range(N)] for i in range(N)]
ret=[[Q(0) for j in range(N)] for i in range(N)]
res=[[Q(0) for j in range(N)] for i in range(N)]
for shift in range(2):
    labels=[tuple(x[(shift+2*k)%N]+x[(shift+2*k+1)%N] for k in range(N//2)) for x in states]
    groups={a:[k for k,b in enumerate(labels) if a==b] for a in set(labels)}
    for ids in groups.values():
        mass=sum(weights[k] for k in ids)
        mu=[sum(weights[k]*states[k][i] for k in ids)/mass for i in range(N)]
        for i,j in product(range(N),repeat=2):
            ret[i][j]+=mass*(mu[i]-means[i])*(mu[j]-means[j])/2
            res[i][j]+=sum(weights[k]*(states[k][i]-mu[i])*(states[k][j]-mu[j]) for k in ids)/2
for i,j in product(range(N),repeat=2):
    assert fine[i][j]==ret[i][j]+res[i][j];checks+=1
    assert ret[i][j]==ret[(i+1)%N][(j+1)%N];checks+=1
    assert res[i][j]==res[(i+1)%N][(j+1)%N];checks+=1
# PSD holds in every real Fourier sector of this exact circulant comparator.
for k in range(N):
    vals=[s.simplify(sum(s.Rational(A[0][j])*s.cos(2*s.pi*k*j/N) for j in range(N))) for A in (fine,ret,res)]
    assert vals[0]==vals[1]+vals[2] and all(v>=0 for v in vals);checks+=1
print(f'{checks} exact assertions PASS')
