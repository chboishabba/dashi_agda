#!/usr/bin/env python3
"""Exact mean-arm radial split on the actual four-pair compact star.
Finite algebra controls, not a physical Wilson gap test.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from math import prod
import sympy as s
rng=Random(408)
checks=0
def ck(x):
    global checks
    assert x
    checks+=1
E=list(combinations(range(4),2))
for _ in range(512):
    beta=F(rng.randrange(1,100),rng.randrange(1,10))
    r=[F(rng.randrange(0,21),20) for a in range(4)]
    R=[F(rng.randrange(-20,21),20) for e in E]
    x=[1-y for y in r]
    delta=[1-r[a]*r[b]*t for (a,b),t in zip(E,R)]
    X=4*beta*sum(delta)
    original=4*beta*sum(r[a]*r[b]*t for (a,b),t in zip(E,R))-24*beta
    baseline=4*beta*sum(R)-24*beta-12*beta*sum(x)
    correction=4*beta*sum(x[a]*x[b]+(1-t)*(1-r[a]*r[b]) for (a,b),t in zip(E,R))
    ck(original==baseline+correction)
    ck(0<=correction<=F(3,4)*X*X/beta)
    for (a,b),t,d in zip(E,R,delta):
        ck(x[a]<=d and x[b]<=d)
        ck(1-r[a]*r[b]<=d)
        ck(1-t<=2*d)
# Exact Haar radial normalization, beta moments and small-x density factor.
ck(s.simplify(8/s.pi*s.beta(s.Rational(3,2),s.Rational(3,2)).rewrite(s.gamma))==1)
for k in range(12):
    ck(s.simplify((8/s.pi*s.beta(s.Rational(k,1)+s.Rational(3,2),s.Rational(3,2))).rewrite(s.gamma))==s.rf(s.Rational(3,2),k)/s.rf(3,k))
# Positive augmented split and composition, for arbitrary correlated orbit weights.
for _ in range(128):
    weights=[F(rng.randrange(1,10)) for j in range(5)]
    A=[F(rng.randrange(10,51),10) for j in range(5)]
    B=[F(rng.randrange(1,11),10) for j in range(5)] # exp(-Delta)
    Z=sum(w*a for w,a in zip(weights,A));Z0=sum(w*b for w,b in zip(weights,B))
    flag=[1-b/a for a,b in zip(A,B)]
    ck(0<=Z0<=Z)
    ck(sum(w*a*p for w,a,p in zip(weights,A,flag))/Z==1-Z0/Z)
    for a,b,p in zip(A,B,flag):ck(p<=(1-1/a)+(1-b))
print(f'{checks} exact rational/symbolic assertions PASS')
