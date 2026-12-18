#!/usr/bin/env python3
"""Exact spinor projection and K4 current controls; not a Wilson gap test."""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as s
rng=Random(408); checks=0

def ck(v):
 global checks
 assert v
 checks+=1

def spin():
 x=[F(rng.randrange(-3,4),5) for _ in range(3)]; t=sum(a*a for a in x)
 q=[(1-t)/(1+t)]+[2*a/(1+t) for a in x]
 a,b,c,d=map(s.Rational,q)
 return s.Matrix([[a+s.I*b,c+s.I*d],[-c+s.I*d,a-s.I*b]])
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1)]
I=s.eye(2); e=s.Matrix([1,0]); E=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
for _ in range(24):
 v=[spin().H*e for a in range(4)]; P=[z*z.H for z in v]; A={ab:spin()*s.Rational(rng.randrange(0,5),4) for ab in E}
 C={ab:s.expand((v[ab[0]].H*A[ab]*v[ab[1]])[0]) for ab in E}
 for a,b in E:
  ck(s.expand(C[a,b]*s.conjugate(C[a,b])-s.trace(P[a]*A[a,b]*P[b]*A[a,b].H))==0)
 for a,b,c in [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]:
  ck(s.expand(C[a,b]*C[b,c]*s.conjugate(C[a,c])-s.trace(P[a]*A[a,b]*P[b]*A[b,c]*P[c]*A[a,c].H))==0)
  n=[s.Matrix([s.expand(s.trace(P[j]*z)) for z in pauli]) for j in [a,b,c]]; x,y,z=n
  ck(s.expand(s.trace(P[a]*P[b]*P[c])-(1+x.dot(y)+y.dot(z)+z.dot(x)+s.I*x.dot(y.cross(z)))/4)==0)
 # phase chart transformation, including zeros.
 ph=[rng.choice([1,-1,s.I,-s.I]) for j in range(4)]
 for a,b in E:ck(s.expand(((ph[a]*v[a]).H*A[a,b]*(ph[b]*v[b]))[0]-s.conjugate(ph[a])*ph[b]*C[a,b])==0)
# K4 integer circulations in oriented edge order. k=(j12,j13,j23)
def flow(k):
 a,b,c=k;return (a+b,-a+c,-b-c,a,b,c)
def div(j):return tuple(sum(n*(int(a==v)-int(b==v)) for n,(a,b) in zip(j,E)) for v in range(4))
for j in product(range(-2,3),repeat=6):
 if div(j)==(0,0,0,0):ck(flow(j[3:])==j)
for k in product(range(-4,5),repeat=3):ck(div(flow(k))==(0,0,0,0))
# Finite Laurent truncation: direct phase integration (zero exponent) and current sum.
# Rational coefficients symmetric and positive, phases fourth roots unity.
for _ in range(12):
 weights=[(F(rng.randrange(1,5)),F(rng.randrange(1,5))) for e0 in E]
 p=[rng.randrange(4) for e0 in E]; counts=[0]*4; flat=F(0)
 for j in product((-1,0,1),repeat=6):
  if div(j)!=(0,0,0,0):continue
  w=F(1)
  for l,n in enumerate(j):w*=weights[l][abs(n)]
  counts[sum(n*z for n,z in zip(j,p))%4]+=w;flat+=w
 ck(counts[1]==counts[3]); ck(flat-(counts[0]-counts[2])==2*counts[2]+2*counts[1]);ck(counts[0]-counts[2]<=flat)
 # gauge shifts of phases leave all cycle phases unchanged.
 g=[rng.randrange(4) for v in range(4)]
 for k in product((-1,0,1),repeat=3):
  j=flow(k);ck(sum(n*(g[a]-g[b]) for n,(a,b) in zip(j,E))==0)
print(f'{checks} exact rational/symbolic assertions PASS')
