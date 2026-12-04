#!/usr/bin/env python3
"""Exact finite checks of distributed path lifts and conditional convolution.
The compact continuous-group estimate is analytic, not inferred from Q8.
"""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from collections import Counter

G=(-4,-3,-2,-1,1,2,3,4)
T=((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1))
def mul(a,b): return (1 if a*b>0 else -1)*T[abs(a)-1][abs(b)-1]
def inv(a): return a if abs(a)==1 else -a
def word(xs):
    u=1
    for x in xs:u=mul(u,x)
    return u
def conv(p,q):return {x:sum(p[y]*q[mul(inv(y),x)] for y in G)/8 for x in G}
def norm(p):return max(abs(v) for v in p.values())
def sub(p):return {x:p[x]-1 for x in G}
def step(x,i,L):return tuple((v+(j==i))%L for j,v in enumerate(x))
def trace(x):return x if abs(x)==1 else 0

def geometry():
    count=0;rng=Random(369)
    for L in (4,6,8):
        sites=list(product(range(L),repeat=4))
        U={(x,i):rng.choice(G) for x in sites for i in range(4)}
        incidence={}
        for x in sites:
            for i,j in combinations(range(4),2):
                p=((x,i,1),(step(x,i,L),j,1),(step(x,j,L),i,-1),(x,j,-1))
                for y,k,s in p:incidence.setdefault((y,k),[]).append(p)
        for axis in range(4):
            for B in range(1,L):
                x=(0,0,0,0);path=[]
                for _ in range(B):path.append((x,axis));x=step(x,axis,L)
                S=set(path);ps=set(p for e in path for p in incidence[e]);assert len(ps)==6*B;count+=1
                assert all(sum((y,k) in S for y,k,s in p)==1 for p in ps);count+=len(ps)
                densities=[]
                for e in path:
                    w={}
                    for g in G:
                        z=sum(trace(word((U[y,k] if (y,k)!=e else g) if s==1 else inv(U[y,k] if (y,k)!=e else g) for y,k,s in p)) for p in incidence[e])
                        w[g]=F(2)**z
                    Z=sum(w.values());densities.append({g:8*w[g]/Z for g in G})
                p={g:F(8*(g==1)) for g in G}
                for d in densities:p=conv(p,d)
                assert sum(p.values())==8;count+=1
                if B<=3:
                    direct={g:F(0) for g in G}
                    for us in product(G,repeat=B):
                        weight=F(1)
                        for d,g in zip(densities,us):weight*=d[g]/8
                        direct[word(us)]+=8*weight
                    assert p==direct;count+=8
                for k in range(1,B):
                    a={g:F(8*(g==1)) for g in G};b=a.copy()
                    for d in densities[:k]:a=conv(a,d)
                    for d in densities[k:]:b=conv(b,d)
                    assert conv(a,b)==p;count+=8
    return count

# Quaternion polynomial algebra through t^2, exact coefficients.
def qmul(a,b):
    w,x,y,z=a;W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def qinv(a):return (a[0],-a[1],-a[2],-a[3])
def add(a,b):return tuple(x+y for x,y in zip(a,b))
O=(F(0),)*4; I=(F(1),F(0),F(0),F(0))
def qm(a,b):return tuple(sumq(qmul(a[i],b[k-i]) for i in range(k+1)) for k in range(3))
def sumq(xs):
    a=O
    for x in xs:a=add(a,x)
    return a
def const(a):return (a,O,O)
def exp(c,v):return (I,tuple(c*x for x in v),(-c*c*sum(x*x for x in v)/2,F(0),F(0),F(0)))
def lift():
    rng=Random(27); count=0
    pool=[I,(F(0),F(1),F(0),F(0)),(F(3,5),F(0),F(4,5),F(0)),(F(5,13),F(0),F(0),F(12,13))]
    for B in (1,2,3,4,8,16,32):
        for _ in range(4):
            u=[rng.choice(pool) for i in range(B)];v=(F(0),F(1,3),F(-2,5),F(4,7));p=I;prodjet=const(I)
            for i,g in enumerate(u,1):
                pnext=qmul(p,g)
                # Prefix translations produce the same distributed path variation.
                left=qm(qm(const(qinv(p)),exp(F(-(i-1),B),v)),qm(exp(F(i,B),v),const(pnext)))
                right=qm(qm(const(qinv(p)),exp(F(1,B),v)),const(pnext))
                assert left==right;count+=12
                prodjet=qm(prodjet,right)
                assert prodjet==qm(exp(F(i,B),v),const(pnext));count+=12
                p=pnext
            assert prodjet==qm(exp(F(1),v),const(p));count+=12
            assert sum(F(1,B)**2 for _ in u)==F(1,B);count+=1
    return count

def contraction():
    rng=Random(19683);count=0
    for _ in range(32):
        # Exact near-Haar probability densities relative to uniform Haar.
        p={g:F(1) for g in G};bound=F(0)
        for n in range(1,13):
            vals=[rng.randrange(-4,5) for _ in G];m=F(sum(vals),8)
            q={g:1+(x-m)/16 for g,x in zip(G,vals)}
            assert sum(q.values())==8 and min(q.values())>0;count+=2
            r=conv(p,q)
            assert sub(r)==conv(sub(p),sub(q));count+=8
            assert norm(sub(r))<=norm(sub(p))*norm(sub(q));count+=1
            assert norm(sub(r))<=F(1,2)**n;count+=1
            # Start from a non-uniform factor after the first check.
            if n==1:r=q
            p=r
            assert norm(sub(p))<=F(1,2)**n;count+=1
        # Arbitrary leftover probability convolution does not increase sup error.
        q={g:F(8*(g==1)) for g in G}
        assert norm(sub(conv(p,q)))<=norm(sub(p));count+=1
    return count

if __name__=='__main__':
    a,b,c=geometry(),lift(),contraction()
    print('geometry/convolution',a,'distributed quaternion jets',b,'zero-mass contraction',c,'PASS',a+b+c)
