#!/usr/bin/env python3
"""Exact finite cochain and smear checks; not a Wilson-law decay calculation."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random


def dist(x,y,L,axes):
    return sum(min((x[i]-y[i])%L,(y[i]-x[i])%L) for i in axes)


def dt(xs,L):
    return max(dist(x,y,L,(0,)) for x in xs for y in xs)


def rad(xs,L):
    return max(dist(xs[0],y,L,(1,2,3)) for y in xs)


def rows(m,B,I):
    L=m*B; out={}; rev=defaultdict(dict)
    for b in product(range(B),repeat=4):
        row=defaultdict(int)
        for u in product(range(m),repeat=4):
            for s in product(range(m),repeat=len(I)):
                a=list(u)
                for i,v in zip(I,s):a[i]+=v
                x=tuple((m*v+w)%L for v,w in zip(b,a));row[x]+=1
        out[b]=dict(row)
        for x,v in row.items():rev[x][b]=v
    assert all(sum(v.values())==m**(4+len(I)) for v in out.values())
    assert len(rev)==L**4 and all(sum(v.values())==m**len(I) for v in rev.values())
    return out,rev


def norm(U,L,R,r):
    a=defaultdict(F)
    for xs,v in U.items():
        if rad(xs,L)<=R:a[xs[0]]+=abs(v)*r**dt(xs,L)
    return max(a.values(),default=F(0))


def transport(U,revs):
    out=defaultdict(F)
    for xs,v in U.items():
        for entries in product(*(rev[x].items() for rev,x in zip(revs,xs))):
            bs,ws=zip(*entries);z=v
            for w in ws:z*=w
            out[bs]+=z
    return dict(out)


def smear(U,L,tests,D,R,r):
    total=F(0)
    for xs,v in U.items():
        z=v
        for x,f in zip(xs,tests):z*=f.get(x,F(0))
        if z:
            assert rad(xs,L)<=R and dt(xs,L)>=D
            total+=z
    cap=sum(abs(v) for v in tests[0].values())
    for f in tests[1:]:cap*=max(map(abs,f.values()),default=F(0))
    assert abs(total)*r**D<=cap*norm(U,L,R,r)


def main():
    rng=Random(369);checks=0;cases=0
    for m,B in ((2,2),(2,3),(3,2)):
        L=m*B; points=list(product(range(L),repeat=4))
        Ilist=[(),(0,),(1,),(0,2),(1,3)]
        cache={I:rows(m,B,I) for I in Ilist};checks+=2*len(cache)
        # Literal support distance control for actual row entries, including
        # periodic aliases, without requiring the spatial and temporal maxima
        # to be attained by the same pair of labels.
        for _ in range(600):
            I,J=rng.choices(Ilist,k=2);a,b=rng.choices(points,k=2)
            x=rng.choice(list(cache[I][1][a]));y=rng.choice(list(cache[J][1][b]))
            assert m*dist(x,y,B,(0,))<=dist(a,b,L,(0,))+2*(m-1);checks+=1
            assert m*dist(x,y,B,(1,2,3))<=dist(a,b,L,(1,2,3))+6*(m-1);checks+=1
        for N in (2,3,4):
            for _ in range(5):
                Is=rng.choices(Ilist,k=N);revs=[cache[I][1] for I in Is]
                U={tuple(rng.choices(points,k=N)):F(rng.randrange(-7,8),rng.randrange(1,5)) for _ in range(30)}
                V=transport(U,revs);r=F(3,2);pref=m**(4+sum(map(len,Is)))
                for R in range(3*(B//2)+1):
                    assert norm(V,B,R,r**m)<=pref*r**(2*(m-1))*norm(U,L,m*R+6*(m-1),r);checks+=1
                # Put tests on two separated time slices; choose arbitrary
                # signed spatial weights on each and a finite spatial radius.
                times=[0]+[L//2]*(N-1);tests=[]
                for t in times:
                    f={x:F(rng.randrange(-3,4),3) for x in points if x[0]==t and x[1]<=1 and x[2]<=1 and x[3]<=1};tests.append(f)
                # Insert nonzero entries in supported tuples as a positive test.
                for _ in range(12): U[tuple(rng.choice(list(f)) for f in tests)]=F(rng.randrange(-5,6),7)
                smear(U,L,tests,L//2,3,r);checks+=1;cases+=1
    print(f'{checks} exact finite assertions PASS; {cases} signed kernel/smear fixtures')


if __name__=='__main__':main()
