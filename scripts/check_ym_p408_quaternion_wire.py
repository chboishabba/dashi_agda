#!/usr/bin/env python3
"""Exact finite quaternion wire/loop moment controls, not a physical gap test."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from random import Random
from math import factorial, prod
rng=Random(408)
checks=0
def ck(v):
    global checks
    assert v
    checks+=1
E=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
I=(F(1),F(0),F(0),F(0))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def cross(x,y): return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
def mul(q,p):
    a,u=q[0],q[1:];b,v=p[0],p[1:];w=cross(u,v)
    return (a*b-dot(u,v),)+tuple(a*y+b*x+z for x,y,z in zip(u,v,w))
def conj(q):return (q[0],)+tuple(-x for x in q[1:])
def unit():
    x=tuple(F(rng.randrange(-4,5),5) for _ in range(3));d=dot(x,x)
    return ((1-d)/(1+d),)+tuple(2*a/(1+d) for a in x)
def moments(d):return prod(range(4,4+d,2))
def pairings(L):
    if not L:
        yield {};return
    a=L[0]
    for i in range(1,len(L)):
        b=L[i]
        for p in pairings(L[1:i]+L[i+1:]):yield {**p,a:b,b:a}
def inventory(m):
    half=[[] for _ in range(4)];other={}
    for e,(a,b) in enumerate(E):
        for i in range(m[e]):
            x=(e,i,a);y=(e,i,b);half[a].append(x);half[b].append(y);other[x]=y;other[y]=x
    return half,other
def loops(p,other):
    todo=set(other);out=[]
    while todo:
        x=min(todo);start=x;path=[]
        while True:
            y=other[x];todo.remove(x);todo.remove(y);path.append((x,y));x=p[y]
            if x==start:break
        out.append(path)
    return out
def words(m):
    half,other=inventory(m)
    if any(len(v)%2 for v in half):return
    for ps in product(*(pairings(v) for v in half)):
        p={k:v for a in ps for k,v in a.items()};yield loops(p,other)
def count_word(ls,word):
    n=0;L=len(word)-1
    for ls0 in ls:
        if len(ls0)!=L:continue
        a=[x[2] for x,y in ls0]
        for b in (a,a[::-1]):
            for i in range(L):n+=tuple(b[i:]+b[:i])==tuple(word[:-1])
    return n
# Loop insertion formula for unnormalized weights at fixed strand counts.
# Compare sums of marked loop embeddings, not the partition itself.
fixtures=[(0,)*6,(1,1,0,1,0,0),(2,0,0,0,0,0),(0,0,0,0,2,0),(0,0,2,0,0,0)]
for W in [(0,1,2,0),(0,1,0),(0,1,3,0)]:
    t=Counter(E.index(tuple(sorted((a,b)))) for a,b in zip(W,W[1:]))
    for m in fixtures:
        mp=tuple(x+t[e] for e,x in enumerate(m));d=[len(v) for v in inventory(m)[0]];dp=[len(v) for v in inventory(mp)[0]]
        base=sum(4**len(l) for l in words(m));marked=sum(4**len(l)*count_word(l,W) for l in words(mp))
        injections=prod(factorial(mp[e])//factorial(m[e]) for e in range(6))
        ck(marked==4*injections*base)
        ck(F(marked,prod(factorial(x) for x in mp)*prod(moments(x) for x in dp))==F(4*base,prod(factorial(x) for x in m)*prod(moments(x) for x in dp)))
# Explicit closed commutator word in the K4 root chart.
W=(0,1,2,0,1,3,0,2,1,0,3,1,0)
for _ in range(100):
    U,V,Z=unit(),unit(),unit(); A={e:I for e in E};A[(1,2)]=U;A[(1,3)]=V;A[(2,3)]=Z
    H=I
    for a,b in zip(W,W[1:]):H=mul(H,A[a,b] if a<b else conj(A[b,a]))
    ck(H==mul(mul(mul(U,V),conj(U)),conj(V)))
    x,y=U[1:],V[1:];c=cross(x,y)
    ck(H[0]==1-2*dot(c,c));ck(dot(H,H)==1)
    ck(1-abs(H[0])==2*min(dot(c,c),1-dot(c,c)))
    # Real 4-dimensional right multiplication trace is 4 Re(q).
    basis=[tuple(F(i==j) for i in range(4)) for j in range(4)]
    ck(sum(mul(e,H)[i] for i,e in enumerate(basis))==4*H[0])
    # Full three-channel Gram invariant: sum of cross norms equals e2(Gram).
    a=[U[1:],V[1:],Z[1:]];g=[[dot(v,w) for w in a] for v in a]
    ck(sum(dot(cross(a[i],a[j]),cross(a[i],a[j])) for i,j in [(0,1),(0,2),(1,2)])==sum(g[i][i]*g[j][j]-g[i][j]**2 for i,j in [(0,1),(0,2),(1,2)]))
# Direct triangle contraction: each vertex degree two, Haar second moment I/4.
for _ in range(20):
    a,b,c=unit(),unit(),unit();basis=[tuple(F(i==j) for i in range(4)) for j in range(4)]
    val=sum(dot(mul(x,a),y)*dot(mul(y,b),z)*dot(mul(z,c),x) for x,y,z in product(basis,repeat=3))/64
    ck(val==mul(mul(a,b),c)[0]/16)
# Two-loop disjoint embedding count including distinct root positions.
for m in [(0,)*6,(0,0,2,0,0,0)]:
    W=(0,1,2,0);t=Counter(E.index(tuple(sorted((a,b)))) for a,b in zip(W,W[1:]));mp=tuple(x+2*t[e] for e,x in enumerate(m))
    base=sum(4**len(l) for l in words(m));total=0
    for ls in words(mp):
        ms=[count_word([l],W) for l in ls];total+=4**len(ls)*sum(a*b for i,a in enumerate(ms) for j,b in enumerate(ms) if i!=j)
    ck(total==16*prod(factorial(mp[e])//factorial(m[e]) for e in range(6))*base)
print(f'{checks} exact rational assertions PASS')
