#!/usr/bin/env python3
"""Exact first-return checks; finite fixtures, not a physical gap test."""
from fractions import Fraction as F
from itertools import product

checks=0
def ck(x):
    global checks
    assert x
    checks+=1

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mv(A,v): return [dot(row,v) for row in A]
def mm(A,B): return [[dot(row,col) for col in zip(*B)] for row in A]
def renewal(u):
    f=[F(0)]
    for n in range(1,len(u)):
        f.append(u[n]-sum(f[k]*u[n-k] for k in range(1,n)))
    return f

for lam in product((F(0),F(1,4),F(3,4),F(1)), repeat=3):
    T=[[lam[i] if i==j else F(0) for j in range(3)] for i in range(3)]
    for v in ([F(1),F(0),F(0)],[F(3,5),F(4,5),F(0)],[F(1,3),F(2,3),F(2,3)]):
        Q=[[F(i==j)-v[i]*v[j] for j in range(3)] for i in range(3)]
        A=mm(mm(Q,T),Q); b=mv(Q,mv(T,v))
        u=[sum(v[i]**2*lam[i]**n for i in range(3)) for n in range(25)]
        f=renewal(u)
        ck(f[1]==dot(v,mv(T,v)))
        w=b
        for n in range(2,len(u)):
            ck(f[n]==dot(b,w));ck(0<=f[n]<=u[n])
            w=mv(A,w)
        ck(sum(f)<=1)
# Atomless gapless comparison: density 3(1-x)^2 on [0,1].
u=[F(6,(n+1)*(n+2)*(n+3)) for n in range(121)]
f=renewal(u)
for n in range(1,len(u)):
    ck(0<=f[n]<=u[n])
    ck(sum(f[1:n+1])<=F(1,3))
    ck(sum(u[:n])==F(3,2)-F(3,(n+1)*(n+2)))
# A rank-one cut can hide an isolated slow eigenstate in a finite model.
q=F(1,2); lam=F(9,10)
ck(lam>q); ck(renewal([lam**n for n in range(12)])[2:]==[0]*10)
print(f'{checks} exact rational assertions PASS')
