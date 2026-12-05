#!/usr/bin/env python3
"""Exact controls for joint-moment telescoping, flat-test factorial bounds,
and finite tensor averaging/rotation generators. Not Wilson integration.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial
from random import Random
import sympy as s


def mul(a, b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)


def tr(a):
    return tuple(zip(*a))


def ident(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))


def perm(p, signs):
    return tuple(tuple(signs[j] if i==p[j] else 0 for j in range(len(p))) for i in range(len(p)))


def rot(i,j,c,t):
    a=[list(row) for row in ident(4)]
    a[i][i]=a[j][j]=c
    a[i][j]=-t; a[j][i]=t
    return tuple(map(tuple,a))


def prod(xs):
    out=Q(1)
    for x in xs: out*=x
    return out


def main():
    checks=0
    rng=Random(369)
    for trial in range(48):
        nstates=12
        weights=[Q(rng.randrange(1,10)) for _ in range(nstates)]
        marks=[[Q(rng.randrange(-7,8),rng.randrange(1,5)) for _ in range(nstates)] for _ in range(7)]
        labels=[rng.randrange(1,5) for _ in range(nstates)]
        for label in set(labels):
            ids=[i for i in range(nstates) if labels[i]==label]
            z=sum(weights[i] for i in ids)
            def moment(ls):
                return sum(weights[i]*prod(marks[j][i] for j in ls) for i in ids)/z
            for n in range(1,8):
                # Repeated labels and arbitrary ordering are permitted.
                ls=[rng.randrange(7) for _ in range(n)]
                lhs=moment(ls)-prod(moment([j]) for j in ls)
                rhs=sum(prod(moment([j]) for j in ls[:k])*(moment(ls[k:])-moment([ls[k]])*moment(ls[k+1:])) for k in range(n-1))
                assert lhs==rhs; checks+=1
    # Verify the precise factorial inequality used for the outer delta>=1 sector.
    # (dn+1)! <= (d+1)^((d+1)n) (n!)^(d+1).
    for d in range(1,13):
        for n in range(1,41):
            assert factorial(d*n+1)<=(d+1)**((d+1)*n)*factorial(n)**(d+1); checks+=1
            # For x>=0 the m-th term is bounded by the finite positive exponential sum.
            m=d*n+1
            for x in (Q(1,7),Q(2),Q(13,3)):
                term=x**m/factorial(m)
                assert 1+x+term>=term; checks+=1
    # Full local H4 stencil symmetry; actual finite stationary measure has only
    # spatial signed permutations and time reflection, not time-space exchange.
    group=[perm(p,sg) for p in permutations(range(4)) for sg in product((-1,1),repeat=4)]
    assert len(set(group))==384; checks+=1
    I=ident(4)
    Z=tuple(tuple(Q(rng.randrange(-8,9),3) for _ in range(4)) for _ in range(4))
    terms=[mul(mul(g,Z),tr(g)) for g in group]
    avg=tuple(tuple(sum(a[i][j] for a in terms)/len(group) for j in range(4)) for i in range(4))
    for g in group:
        assert mul(g,tr(g))==I; checks+=1
        assert mul(mul(g,avg),tr(g))==avg; checks+=1
    assert avg==tuple(tuple(sum(Z[k][k] for k in range(4))/4 if i==j else 0 for j in range(4)) for i in range(4)); checks+=1
    c,t=Q(3,5),Q(4,5)
    R=rot(0,1,c,t)
    assert mul(R,tr(R))==I; checks+=1
    assert s.Matrix(R).det()==1; checks+=1
    for i in (1,2,3):
        p=list(range(4));p[1],p[i]=p[i],p[1]
        g=perm(p,[1]*4)
        assert g[0][0]==1; checks+=1
        assert mul(mul(g,R),tr(g))==rot(0,i,c,t); checks+=1
    for i,j in permutations((1,2,3),2):
        A=rot(0,i,0,1)
        assert mul(mul(A,rot(0,j,c,t)),tr(A))==rot(i,j,c,t); checks+=1
    # Trace recurrence verifies nonintegral traces for a finite prefix only.
    a,b=Q(2),2*c
    for k in range(1,81):
        assert b.denominator==5**k; checks+=1
        a,b=b,2*c*b-a
    print(f'{checks} exact assertions PASS')


if __name__=='__main__':
    main()
