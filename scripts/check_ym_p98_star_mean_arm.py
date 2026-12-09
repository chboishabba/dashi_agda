#!/usr/bin/env python3
"""Exact compact-star minimizing-frame field cancellation and mean-arm algebra.
Balanced rational fixtures are stationary, not certified global minima.
No continuous Wilson integration or physical gap test.
"""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
import sympy as s
rng=Random(408)
checks=0

def ck(x):
    global checks
    assert x
    checks+=1

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sc(c,a): return tuple(c*x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return add(a,sc(-1,b))
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def qm(a,b): return (a[0]*b[0]-dot(a[1:],b[1:]),)+add(add(sc(a[0],b[1:]),sc(b[0],a[1:])),cross(a[1:],b[1:]))
def conj(a): return (a[0],)+sc(-1,a[1:])
def unit():
    v=tuple(F(rng.randrange(-3,4),7) for _ in range(3)); n=dot(v,v)
    return ((1-n)/(1+n),)+sc(2/(1+n),v)
I=(F(1),F(0),F(0),F(0)); Z=(F(0),)*4
E=[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2]
P=list(combinations(range(4),2))
for _ in range(40):
    # Disjoint square and mixed triangular cycle fixtures, both balanced.
    V={(i,j):I for i,j in E}
    cycles=[[0,2,4,0],[1,3,5,1],[0,6,1,7,0]]
    for path in cycles:
        v=unit()
        for i,j in zip(path,path[1:]):
            k=tuple(sorted((i,j)));ck(V[k]==I);V[k]=v if i<j else conj(v)
    def v(i,j): return V[i,j] if i<j else conj(V[j,i])
    for i in range(8):
        total=Z
        for j in range(8):
            if i//2!=j//2: total=add(total,v(i,j))
        ck(total[1:]==(0,0,0))
    q=[unit() for _ in range(8)]
    energy=sum(1-qm(qm(q[i],v(i,j)),conj(q[j]))[0] for i,j in E)
    m0=sum(1-V[e][0] for e in E)
    # Only test energy-dominates-minimum premise on these exact fixtures.
    ck(energy>=m0)
    delta2=2*energy
    for e in E:ck(dot(sub(V[e],I),sub(V[e],I))<=delta2)
    for i,j in combinations(range(8),2):
        diff=sub(q[i],q[j]);ck(dot(diff,diff)<= (4 if i//2!=j//2 else 16)*delta2)
    m=[sc(F(1,2),add(q[2*a],q[2*a+1])) for a in range(4)]
    d=[sc(F(1,2),sub(q[2*a],q[2*a+1])) for a in range(4)]
    def hat(a,b,i,j):
        out=Z
        for k,l in product(range(2),repeat=2):out=add(out,sc(F((-1)**(i*k+j*l),4),v(2*a+k,2*b+l)))
        return out
    for a in range(4):
        Q=Z; H=F(0); Hdiff=F(0)
        for b in range(4):
            if b==a:continue
            w=hat(a,b,1,0);Q=add(Q,w)
            H+=4*qm(qm(d[a],w),conj(m[b]))[0]
            Hdiff+=4*qm(qm(d[a],w),conj(sub(m[b],m[a])))[0]
        ck(Q[1:]==(0,0,0));ck(dot(m[a],d[a])==0);ck(H==Hdiff)
        ck(H*H<=96**2*delta2**3)
    for a,b in P:
        J=4*qm(qm(d[a],hat(a,b,1,1)),conj(d[b]))[0]
        ck(J*J<=16**2*delta2**3)
# Minimal number of field/pair insertions to obtain each mask.
B=[(i,) for i in range(4)]+P
for u in product((0,1),repeat=4):
    costs=[]
    for bits in product((0,1),repeat=10):
        if tuple(sum(b for e,b in zip(B,bits) if a in e)%2 for a in range(4))==u:costs.append(sum(bits))
    ck(min(costs)==(sum(u)+1)//2)
# Exact radial Haar density normalization and even moments.
r=s.symbols('r', nonnegative=True)
for k in range(5):
    val=8/s.pi*s.gamma(s.Rational(3,2)+k)*s.gamma(s.Rational(3,2))/s.gamma(3+k)
    ck(s.simplify(val- s.rf(s.Rational(3,2),k)/s.rf(3,k))==0)
print(f'{checks} exact rational/symbolic assertions PASS')
