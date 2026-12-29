#!/usr/bin/env python3
"""Exact SU2 quaternion Wilson plaquette Hessian jets at the identity.

For each ordered plaquette q0 q1 q2 q3 with inverse signs ++--,
return D²(1-Re product) in two free link/color slots, expanded in
background quaternion-vector variables z0..z3 through degree 2.
Coefficients are exact fractions; no floating numerical differentiation.
"""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict

ZERO=(0,0,0,0)
SIGNS=(1,1,-1,-1)
def mon(i,degree=1):
    x=[0]*4;x[i]=degree;return tuple(x)
def add(*parts):
    out=defaultdict(Q)
    for p in parts:
        for k,v in p.items():out[k]+=v
    return {k:v for k,v in out.items() if v}
def neg(p):return {k:-v for k,v in p.items()}
def mul(p,q):
    out=defaultdict(Q)
    for a,v in p.items():
        for b,w in q.items():
            k=tuple(x+y for x,y in zip(a,b))
            if sum(k)<=2:out[k]+=v*w
    return {k:v for k,v in out.items() if v}
def qmul(x,y):
    scalar=add(mul(x[0],y[0]),neg(add(*(mul(x[i],y[i]) for i in range(1,4)))))
    vec=[]
    for i in range(1,4):
        a,b=([2,3],[3,1],[1,2])[i-1]
        vec.append(add(mul(x[0],y[i]),mul(x[i],y[0]),
                       mul(x[a],y[b]),neg(mul(x[b],y[a]))))
    return [scalar]+vec
def base(i):
    return [add({ZERO:Q(1)},{mon(i,2):Q(-1,2)}),
            {},{},{mon(i):Q(SIGNS[i])}]
def first(i,c):
    return [{mon(i):Q(-1)} if c==2 else {},
            {ZERO:Q(SIGNS[i])} if c==0 else {},
            {ZERO:Q(SIGNS[i])} if c==1 else {},
            {ZERO:Q(SIGNS[i])} if c==2 else {}]
def second(i,c,d):
    p={}
    if c==d:p=add({ZERO:Q(-1)},{mon(i,2):Q(-1,2)})
    if c==d==2:p=add(p,{mon(i,2):Q(-1)})
    return [p,{},{},{}]
def derivative(l,c,m,d):
    factors=[base(i) for i in range(4)]
    if l==m:factors[l]=second(l,c,d)
    else:factors[l]=first(l,c);factors[m]=first(m,d)
    q=factors[0]
    for f in factors[1:]:q=qmul(q,f)
    return neg(q[0])
TENSORS={k:derivative(*k) for k in product(range(4),range(3),range(4),range(3))}
def verify():
    for (l,c,m,d),coeff in TENSORS.items():
        assert coeff==TENSORS[m,d,l,c]
        assert coeff.get(ZERO,Q(0))==(Q(SIGNS[l]*SIGNS[m]) if c==d else Q(0))
    assert sum(len([k for k in v if sum(k)==1]) for v in TENSORS.values())==48
    assert sum(len([k for k in v if sum(k)==2]) for v in TENSORS.values())==252
    print("PASS 144 exact quaternion Hessian jets, symmetric, signed-curl")
if __name__=="__main__":verify()
