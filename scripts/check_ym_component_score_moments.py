#!/usr/bin/env python3
"""Exact finite controls for conditional component score/log-jet bounds.
Not continuous Wilson integration or physical mass-gap certification.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import factorial
from random import Random


def parts(xs):
    if not xs:
        yield (); return
    x,*ys=xs
    for p in parts(ys):
        yield ((x,),)+p
        for j in range(len(p)):
            yield p[:j]+((x,)+p[j],)+p[j+1:]


def cumulant(xs,moment):
    return sum(Q((-1)**(len(p)-1)*factorial(len(p)-1))*prod(moment(B) for B in p) for p in parts(list(xs)))


def prod(xs):
    a=Q(1)
    for x in xs:a*=x
    return a


def mul(a,b,n):
    out=[Q(0)]*(1<<n)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if not i&j:out[i|j]+=x*y
    return out


def main():
    rng=Random(369); checks=0
    # Mixed log jets in the square-free source ring; all original interaction
    # derivatives (including direct derivatives of size >=2) are retained.
    for n in range(2,5):
        for _ in range(24):
            states=4; weights=[rng.randint(1,5) for _ in range(states)]; weights=[Q(x,sum(weights)) for x in weights]
            S=[[Q(0)]+[Q(rng.randint(-3,3),3) for _ in range((1<<n)-1)] for i in range(states)]
            Z=[Q(0)]*(1<<n)
            for w,s in zip(weights,S):
                term=[Q(1)]+[Q(0)]*((1<<n)-1)
                for k in range(n+1):
                    if k:term=mul(term,[-x for x in s],n)
                    for j,v in enumerate(term):Z[j]+=w*v/factorial(k)
            assert Z[0]==1;checks+=1
            u=Z[:];u[0]-=1
            term=[Q(1)]+[Q(0)]*((1<<n)-1); F=[Q(0)]*(1<<n)
            for k in range(1,n+1):
                term=mul(term,u,n)
                for j,v in enumerate(term):F[j]+=Q((-1)**k,k)*v
            for mask in range(1,1<<n):
                indices=[j for j in range(n) if mask>>j&1]
                rhs=Q(0)
                for p in parts(indices):
                    ms=[sum(1<<j for j in B) for B in p]
                    rhs+=(-1)**(len(p)+1)*cumulant(ms,lambda B:sum(w*prod(s[j] for j in B) for w,s in zip(weights,S)))
                assert F[mask]==rhs;checks+=1
    # Positive conditional law: product given S, correlated unconditionally.
    # Use integer energy E and exp(theta E)=2**E to keep exact arithmetic.
    for _ in range(80):
        n=3; ws=[Q(1,3)]*3; laws=[]
        for s in range(3):
            rows=[]
            for c in range(n):
                a=[rng.randint(1,6) for _ in range(4)];rows.append([Q(v,sum(a)) for v in a])
            laws.append(rows)
        M=[[sum(w*2**e for e,w in enumerate(row)) for row in rows] for rows in laws]
        for k in range(1,n+1):
            for I in combinations(range(n),k):
                lhs=sum(w*prod(M[s][c] for c in I) for s,w in enumerate(ws))
                rhs=sum(w*prod(laws[s][c][e]*2**e for c,e in zip(I,es)) for s,w in enumerate(ws) for es in product(range(4),repeat=k))
                assert lhs==rhs;checks+=1
                for threshold in (2,4,8):
                    event=sum(w for s,w in enumerate(ws) if all(M[s][c]>=threshold for c in I))
                    assert event*threshold**k<=lhs;checks+=1
    # Cauchy-Schwarz collective two-direction budget (squared).
    for _ in range(500):
        a=[rng.randint(0,10) for _ in range(10)];b=[rng.randint(0,10) for _ in a]
        assert sum(x*y for x,y in zip(a,b))**2<=sum(x*x for x in a)*sum(y*y for y in b);checks+=1
    print(f'{checks} exact finite assertions PASS')


if __name__=='__main__':main()
