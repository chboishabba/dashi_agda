#!/usr/bin/env python3
"""Exact cyclic winding trace/positive grade reduction on finite fixtures."""
from fractions import Fraction as F
from itertools import product
from random import Random
rng = Random(408)
checks = 0

def ck(ok):
    global checks
    assert ok
    checks += 1

# Cyclotomic field Q(zeta), zeta^2=-1-zeta.
Z = [(F(1),F(0)), (F(0),F(1)), (F(-1),F(-1))]
zero = (F(0),F(0))
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1])
def conj(a): return (a[0]-a[1],-a[1])
def scale(t,a): return (t*a[0],t*a[1])
def sm(a):
    v=zero
    for x in a: v=add(v,x)
    return v

def mm(a,b): return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def tr(a): return sum(a[i][i] for i in range(len(a)))
def matpow(a,n):
    t=[[F(int(i==j)) for j in range(len(a))] for i in range(len(a))]
    for _ in range(n): t=mm(t,a)
    return t

def tensor_trace_controls(lam,H,f,k,r,s):
    # Original complete translated difference B=H P^k-P^k H.
    d=len(lam); w=f+k; L=2*w+r+s
    B=[[H[i][j]*(lam[j]**k-lam[i]**k) for j in range(d)] for i in range(d)]
    # All fixtures use diagonal P in its eigenbasis, including degeneracy/null.
    X=list(product(range(d),repeat=3))
    tv={x:lam[x[0]]*lam[x[1]]*lam[x[2]] for x in X}
    def mark(x,y):
        ans=[]
        for j in range(3):
            if all(x[l]==y[l] for l in range(3) if l!=j):
                a=B[x[j]][y[j]]
                for l in range(3):
                    if l!=j:a*=lam[x[l]]**w
                ans.append(scale(a/3,Z[-j%3]))
        return sm(ans)
    M={(x,y):mark(x,y) for x in X for y in X}
    C=[]
    for t in range(3):
        C.append(sm(scale(tv[y]**r*tv[x]**s,mul(M[x,y],conj(M[x[t:]+x[:t],y]))) for x in X for y in X))
    grades=[scale(F(1,3),sm(mul(Z[(t*q)%3],C[t]) for t in range(3))) for q in range(3)]
    ck(all(g[1]==0 and g[0]>=0 for g in grades))
    ck(sm(grades)==C[0]);ck(C[2]==conj(C[1]))
    ZL=sum(x**L for x in lam)
    def R(u,L1):
        return sum(B[i][j]**2*lam[j]**u*lam[i]**(L1-2*w-u) for i in range(d) for j in range(d))
    ck(C[0]==(ZL**2*R(r,L)/3,F(0)))
    # Either sign convention is allowed if used consistently: explicit rotation fixes it.
    expected=[scale(F(1,3),sm(scale(R(r+j*L,3*L),Z[(j*t)%3]) for j in range(3))) for t in (1,2)]
    ck(C[1:]==expected or C[1:]==expected[::-1])
    if all(H[i][j]==H[j][i] or H[i][j]==-H[j][i] for i in range(d) for j in range(d)) and all(B[i][j]**2==B[j][i]**2 for i in range(d) for j in range(d)) and r<=s:
        ck(R(r,3*L)>=R(r+L,3*L));ck(R(r,3*L)>=R(r+2*L,3*L))
        ck(grades[0][0]>=C[0][0]/3)
        ck(grades[0][0]<=C[0][0])

for lam in [(F(1),F(1,2)),(F(1),F(0)),(F(1),F(1,2),F(1,3)),(F(1),F(1),F(1,4)),(F(1),F(2,3),F(0))]:
    d=len(lam)
    for _ in range(3):
        H=[[F(rng.randrange(-5,6),3) for j in range(d)] for i in range(d)]
        S=[[(H[i][j]+H[j][i])/2 for j in range(d)] for i in range(d)]
        for A in [H,S]:
            for f,k,r,s in [(1,1,1,2),(1,2,2,3),(2,1,3,1),(1,1,2,2)]:
                tensor_trace_controls(lam,A,f,k,r,s)
print(f'{checks} exact rational/cyclotomic assertions PASS')
