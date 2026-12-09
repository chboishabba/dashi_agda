#!/usr/bin/env python3
"""Finite geometry and exact conditional-cumulant controls, not Wilson sampling."""
from itertools import product, combinations
from fractions import Fraction as Q
from math import factorial
from random import Random


def step(x,i,L,s=1):
    y=list(x); y[i]=(y[i]+s)%L; return tuple(y)


def face(x,i,j,L):
    return ((x,i),(step(x,i,L),j),(step(x,j,L),i),(x,j))


def partitions(xs):
    if not xs:
        yield (); return
    x,*ys=xs
    for p in partitions(ys):
        yield ((x,),)+p
        for i in range(len(p)):
            yield p[:i]+((x,)+p[i],)+p[i+1:]


def cumulant(indices,moment):
    out=Q(0)
    for p in partitions(list(indices)):
        v=Q((-1)**(len(p)-1)*factorial(len(p)-1))
        for B in p: v*=moment(B)
        out+=v
    return out


def geometry():
    checks=0
    for b in (2,3,4):
        N=3; L=b*N; roots=list(product(range(N),repeat=4)); paths={}
        for r in roots:
            for i in range(4):
                x=tuple(b*t for t in r)
                for _ in range(b):
                    assert (x,i) not in paths; paths[x,i]=(r,i); checks+=1
                    assert any(t%b==0 for t in x); checks+=1
                    x=step(x,i,L)
                assert x==tuple(b*t for t in step(r,i,N)); checks+=1
        counts={}
        for x in product(range(L),repeat=4):
            for i,j in combinations(range(4),2):
                F=face(x,i,j,L); keys=[paths[e] for e in F if e in paths]
                assert len(keys)==len(set(keys)); checks+=1
                if x[i]%b==b-1 and x[j]%b==b-1:
                    r=tuple(t//b for t in x)
                    counts[r,i,j]=counts.get((r,i,j),0)+1
        assert len(counts)==6*N**4; checks+=1
        assert all(v==b*b for v in counts.values()); checks+=len(counts)
        # One reference link occurs in six literal coarse plaquettes.
        target=((0,0,0,0),0)
        assert sum(target in face(r,i,j,N) for r in roots for i,j in combinations(range(4),2))==6; checks+=1
    return checks


def conditional():
    rng=Random(369); checks=0
    for r in range(2,6):
        for _ in range(20):
            ns,nh=4,3
            ps=[Q(1,ns)]*ns
            # Actual positive normalized conditional H law within delta of uniform.
            rows=[]
            for s in range(ns):
                x,y=(rng.randint(-2,2) for _ in range(2)); rows.append([Q(1,3)+Q(x,60),Q(1,3)+Q(y,60),Q(1,3)-Q(x+y,60)])
            ph=[sum(ps[s]*rows[s][h] for s in range(ns)) for h in range(nh)]
            delta=max(abs(3*v-1) for row in rows for v in row); a=2*delta/(1-delta)
            f=[[Q(rng.randint(-4,4),3) for s in range(ns)] for j in range(r)]
            caps=[max(map(abs,F)) for F in f]
            def moment(B,law):
                out=Q(0)
                for s,w in enumerate(law):
                    v=w
                    for j in B:v*=f[j][s]
                    out+=v
                return out
            laws=[[ps[s]*rows[s][h]/ph[h] for s in range(ns)] for h in range(nh)]
            for h in range(nh):
                for s in range(ns):
                    assert abs(laws[h][s]/ps[s]-1)<=a; checks+=1
            def k(B,law):return cumulant(B,lambda J:moment(J,law))
            def cap(B):
                out=Q(1)
                for j in B:out*=caps[j]
                return out
            def err(B):return cap(B)*sum(factorial(len(p)-1)*((1+a)**len(p)-1) for p in partitions(list(B)))
            ks={}; base={}
            for n in range(1,r+1):
                for B in combinations(range(r),n):
                    base[B]=k(B,ps);ks[B]=[k(B,law) for law in laws]
                    for h in range(nh):
                        assert abs(ks[B][h]-base[B])<=err(B); checks+=1
            # Brillinger's total cumulance, exact with actual retained marginal.
            total=Q(0)
            for p in partitions(list(range(r))):
                def outer(J):
                    out=Q(0)
                    for h,w in enumerate(ph):
                        v=w
                        for j in J:v*=ks[tuple(sorted(p[j]))][h]
                        out+=v
                    return out
                outer_k=cumulant(range(len(p)),outer);total+=outer_k
                if len(p)>1:
                    prod=Q(1)
                    for B in p:prod*=err(tuple(sorted(B)))
                    c=sum(factorial(len(q)-1) for q in partitions(list(range(len(p)))))
                    assert abs(outer_k)<=c*prod;checks+=1
            assert total==base[tuple(range(r))];checks+=1
            # A normalized Haar-like reference density can hide an arbitrarily
            # strong bare corner factor; integrated remainder cancels it exactly.
            bare=[Q(1),Q(1,2)**(r*r),Q(1,3)**(r*r)]
            remainder=[ph[h]/bare[h] for h in range(nh)]
            assert all(bare[h]*remainder[h]==ph[h] for h in range(nh));checks+=1
            assert remainder[1]/remainder[0]==ph[1]/ph[0]*2**(r*r);checks+=1
    return checks


if __name__=='__main__':
    a,b=geometry(),conditional();print(f'{a} exact geometry; {b} exact conditional cumulance / ratio controls; {a+b} PASS')
