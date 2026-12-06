#!/usr/bin/env python3
"""Exact finite controls of patch gauge matching, local conditional law and rows.
Not a continuous Wilson or analytic halo computation.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import comb

rng=Random(369)
checks=0
def ck(ok):
    global checks
    assert ok
    checks+=1

# Q8 unit quaternions: noncommutative gauge/path bookkeeping on literal
# rectangular plaquettes. q=(real,i,j,k), multiplication is exact.
I=(1,0,0,0)
Q8=[tuple(s if i==j else 0 for i in range(4)) for j in range(4) for s in (-1,1)]
def mul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def prodq(xs):
    q=I
    for x in xs:q=mul(q,x)
    return q
def dist2(a,b=I):return sum((x-y)**2 for x,y in zip(a,b))
def add(x,j):return tuple(y+(i==j) for i,y in enumerate(x))
for d,L in ((2,5),(3,3),(4,2)):
    sites=list(product(range(L+1),repeat=d)); edges=[(x,j) for x in sites for j in range(d) if x[j]<L]
    for trial in range(12):
        u={e:rng.choice(Q8) for e in edges}
        paths={}
        for x in sites:
            y=(0,)*d; p=[]
            for j in range(d):
                for _ in range(x[j]):p.append(u[y,j]);y=add(y,j)
            paths[x]=prodq(p)
        v={(x,j):prodq((paths[x],u[x,j],inv(paths[add(x,j)]))) for x,j in edges}
        for x,j in edges:
            # Compare coordinate-order root path to path followed by edge.
            # Move the final j step across every higher-coordinate step.
            word=[k for k in range(d) for _ in range(x[k])]+[j]
            def hol(word):
                y=(0,)*d;p=[]
                for k in word:p.append(u[y,k]);y=add(y,k)
                return prodq(p)
            current=hol(word); stepcount=0; sumdist=0; k=len(word)-1
            while k>0 and word[k-1]>word[k]:
                prev=current; word[k-1],word[k]=word[k],word[k-1];current=hol(word)
                stepcount+=1;sumdist+=dist2(prev,current);k-=1
            ck(current==paths[add(x,j)])
            ck(stepcount==sum(x[j+1:]))
            ck(dist2(v[x,j])<=stepcount*sumdist)
        for x in sites:
            for j in range(d):
                for k in range(j+1,d):
                    if x[j]==L or x[k]==L:continue
                    p=prodq((u[x,j],u[add(x,j),k],inv(u[add(x,k),j]),inv(u[x,k])))
                    q=prodq((v[x,j],v[add(x,j),k],inv(v[add(x,k),j]),inv(v[x,k])))
                    ck(q==prodq((paths[x],p,inv(paths[x]))))
                    ck(dist2(q)==dist2(p))
# Nonproduct finite conditional comparator: exact interior conditional law
# depends only on its boundary, not on arbitrary exterior weights.
# Two-state transfer with rational positive entries, eigenratio 1/3.
P=((F(2,3),F(1,3)),(F(1,3),F(2,3)))
def power(n):
    a=F(1,3)**n
    return (((1+a)/2,(1-a)/2),((1-a)/2,(1+a)/2))
for N in range(3,12):
    for i in range(1,N):
        for j in range(i,N):
            d=min(i,N-j)
            for a,b,c,e in product((0,1),repeat=4):
                W=power(N); U=power(i); V=power(j-i); Z=power(N-j)
                p={(x,y):U[a][x]*V[x][y]*Z[y][b]/W[a][b] for x,y in product((0,1),repeat=2)}
                q={(x,y):U[c][x]*V[x][y]*Z[y][e]/W[c][e] for x,y in product((0,1),repeat=2)}
                ck(sum(p.values())==sum(q.values())==1)
                ck(sum(abs(p[k]-q[k]) for k in p)/2<=4*F(1,3)**d)
# Interior mark mixtures with a finite rare boundary failure: exact law
# replacement error <=2 sup mark times failure mass plus good error.
for _ in range(500):
    f=[F(rng.randrange(-8,9),8) for _ in range(3)]
    eps=F(rng.randrange(0,8),128); t=F(rng.randrange(0,8),128)
    ref=f[0]; a=(1-eps)*f[0]+eps*f[1]; b=(1-t)*f[0]+t*f[2]
    ck(abs(a-b)<=2*(eps+t));ck(abs(a-ref)<=2*eps)
# Rational geometric row reserve: polynomial multiplicity is absorbed by
# a fixed smaller exponential weight (finite truncated check).
for n in range(1,8):
    for R in range(1,40):
        ck((R+1)**n * F(1,2)**R <= sum((k+1)**n*F(1,2)**k for k in range(40)))
print(f'{checks} exact assertions PASS')
