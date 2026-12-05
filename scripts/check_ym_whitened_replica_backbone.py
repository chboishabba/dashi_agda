#!/usr/bin/env python3
"""Finite exact controls for regular whitened replica Walsh bounds, not Wilson integration."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import prod
rng=Random(369)
checks=0
def ck(b):
    global checks
    assert b
    checks+=1
# Exact two-replica monomial expansion: repeated indices retained via XOR.
for n in range(1,7):
    for _ in range(80):
        a=[F(rng.randrange(-8,9),8) for i in range(n)]
        b=[F(rng.randrange(-8,9),8) for i in range(n)]
        indices=[rng.randrange(n) for k in range(rng.randrange(1,9))]
        pol={0:F(1)}
        for i in indices:
            m=(a[i]+b[i])/2; d=(a[i]-b[i])/2
            nxt={}
            for t,c in pol.items():
                nxt[t]=nxt.get(t,F(0))+m*c
                nxt[t^(1<<i)]=nxt.get(t^(1<<i),F(0))+d*c
            pol=nxt
        even={t:2*c for t,c in pol.items() if t.bit_count()%2==0}
        ck(sum(abs(c) for c in even.values())<=2*prod(max(abs(a[i]),abs(b[i])) for i in indices))
        for x in range(1<<n):
            direct=prod(b[i] if x>>i&1 else a[i] for i in indices)+prod(a[i] if x>>i&1 else b[i] for i in indices)
            ck(direct==sum(c*(-1)**((t&x).bit_count()%2) for t,c in even.items()))
# Exact whitening of a non-diagonal rational Gram via an invertible rational
# factor T (not the symmetric square root). Quadratic pair signs cancel after
# whitening; actual analytic proof uses the localized symmetric square root.
for _ in range(90):
    a=F(rng.randrange(-4,5),5); b=F(rng.randrange(1,6),4)
    # S=[[1,a],[0,b]], H=S^t S, T=S^-1.
    for x,y in product(range(-2,3),repeat=2):
        v=F(x)-a*F(y)/b; w=F(y)/b
        ck((v+a*w)**2+(b*w)**2==x*x+y*y)
# Weighted path majorant: enumerate all walks in a finite positive symmetric
# kernel, compare exponential distance tilt to its row-norm geometric bound.
N=7; z=F(2); q=F(1,3)
K=[[F(1,48) if abs(i-j)==1 else F(1,192) if abs(i-j)==2 else F(0) for j in range(N)] for i in range(N)]
ck(max(sum(K[i][j]*z**abs(i-j) for j in range(N)) for i in range(N))<=q)
for i in range(N):
    v=[F(j==i) for j in range(N)]
    for l in range(1,9):
        v=[sum(v[k]*K[k][j] for k in range(N)) for j in range(N)]
        ck(sum(v[j]*z**abs(i-j) for j in range(N))<=q**l)
        for j in range(N): ck(v[j]*z**abs(i-j)<=q**l)
print(f'{checks} exact assertions PASS')
