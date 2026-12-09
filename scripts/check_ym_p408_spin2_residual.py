#!/usr/bin/env python3
"""Finite exact controls: spin-2 residual and neutral second moment.
No continuous Wilson integration or gap verification.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from random import Random
rng = Random(408)
checks = 0

def ck(x):
    global checks
    assert x
    checks += 1

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def outer(a,b): return [[x*y for y in b] for x in a]
def transpose(a): return list(zip(*a))
def mm(a,b): return [[dot(x,y) for y in transpose(b)] for x in a]
def mv(a,b): return [dot(x,b) for x in a]
def hs(a,b): return sum(dot(x,y) for x,y in zip(a,b))
def st(a):
    z=dot(a,a)/3
    return [[a[i]*a[j]-(z if i==j else 0) for j in range(3)] for i in range(3)]
def rot(q):
    s,x,y,z=q
    return [[1-2*(y*y+z*z),2*(x*y-s*z),2*(x*z+s*y)],
            [2*(x*y+s*z),1-2*(x*x+z*z),2*(y*z-s*x)],
            [2*(x*z-s*y),2*(y*z+s*x),1-2*(x*x+y*y)]]
def cayley(v):
    d=1+dot(v,v)
    return ((1-dot(v,v))/d,)+tuple(2*x/d for x in v)
# 24 proper signed permutations: exact rotational second-moment cubature
O=[]
for p in permutations(range(3)):
    parity=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
    for s in product((-1,1),repeat=3):
        if parity*s[0]*s[1]*s[2]==1:
            O.append([[Q(s[i] if p[i]==j else 0) for j in range(3)] for i in range(3)])
for _ in range(600):
    a,b,v=[[Q(rng.randrange(-8,9),5) for _ in range(3)] for j in range(3)]
    R=rot(cayley(v)); A,B=st(a),st(b)
    Z=mm(mm(R,B),transpose(R))
    scalar=dot(a,a)*dot(b,b)/3
    ck(dot(a,mv(R,b))**2==scalar+hs(A,Z))
    ck(hs(A,A)==Q(2,3)*dot(a,a)**2)
    ck(hs(B,B)==Q(2,3)*dot(b,b)**2)
    ck(hs(Z,Z)==hs(B,B))
    ck(sum(dot(a,mv(S,b)) for S in O)==0)
    ck(sum(dot(a,mv(S,b))**2 for S in O)/len(O)==scalar)
    ck(all(sum(mm(mm(S,B),transpose(S))[i][j] for S in O)==0 for i in range(3) for j in range(3)))
# Actual scalar covariance survives an independent exact angular average.
for p in (Q(1,5),Q(1,2),Q(4,5)):
    for alpha,beta in product((Q(1,3),Q(2),Q(5)),repeat=2):
        pairs=[(p,[alpha,0,0],[beta,0,0]),(1-p,[0,0,0],[0,0,0])]
        x=sum(w*dot(a,a) for w,a,b in pairs)
        y=sum(w*dot(b,b) for w,a,b in pairs)
        raw=sum(w*dot(a,a)*dot(b,b) for w,a,b in pairs)
        pair2=sum(w*sum(dot(a,mv(S,b))**2 for S in O)/len(O) for w,a,b in pairs)
        ck(3*pair2-x*y==raw-x*y)
        ck(raw-x*y>0)
print(f'{checks} exact assertions PASS')
