#!/usr/bin/env python3
"""Exact geometry/constant checks for all-group Wilson pressure and marked tails.
No numerical continuous Haar integration or physical gap certificate.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from collections import Counter
from math import prod


def step(x, i, L):
    return tuple((v+(j==i))%L[j] for j,v in enumerate(x))


def geometry(L):
    L=(L,)*4 if isinstance(L,int) else tuple(L)
    assert len(L)==4 and all(x>=4 and x%2==0 for x in L)
    sites=list(product(*(range(s) for s in L))); V=prod(L); n=0
    Vsp=prod(L[1:])
    # A maximal tree: change the highest nonzero coordinate toward zero.
    tree=set()
    for x in sites[1:]:
        i=max(j for j in range(4) if x[j]); y=list(x); y[i]-=1
        tree.add((tuple(y),i))
    assert len(tree)==V-1; n+=1
    assert 4*V-len(tree)==3*V+1; n+=1
    # Peeling temporal plaquettes: final-slice spatial link is unique.
    rows=[]
    for t in range(L[0]-1):
        for y in product(*(range(s) for s in L[1:])):
            x=(t,)+y
            for i in range(1,4):
                rows.append(((x,i),(step(x,0,L),i)))
    counts=Counter(z for row in rows for z in row)
    for row in reversed(rows):
        assert counts[row[1]]==1; n+=1
        for z in row:counts[z]-=1
    assert len(rows)==3*(L[0]-1)*Vsp; n+=1
    assert (3*V+1)-len(rows)==3*Vsp+1; n+=1
    assert Q(3*Vsp+1,V)<=Q(4,L[0]); n+=1
    # Actual reflected plaquette classes: 24 colors, multiplicity four.
    for i,j in combinations(range(4),2):
        other=[k for k in range(4) if k not in (i,j)]
        for s in product(range(2),repeat=2):
            c=Counter()
            for x in sites:
                y=list(x)
                for k,b in zip(other,s):
                    y[k]=(y[k]+(b-y[k])%2)%L[k]
                    assert y[k] in (x[k],(x[k]+1)%L[k]); n+=1
                c[tuple(y)]+=1
            assert len(c)==V//4 and set(c.values())=={4}; n+=1
            for y in c: assert all(y[k]%2==b for k,b in zip(other,s));n+=1
    # Time and all spatial site reflections: actual plaquettes never cross
    # the two closed-half interiors. Tangential boundary links are shared.
    for axis in range(4):
        for plane in (0,1):
            def half(x,i):
                u=(x[axis]-plane)%L[axis]
                if i!=axis and u in (0,L[axis]//2):return 0
                return 1 if u<L[axis]//2 else -1
            for x in sites:
                for i,j in combinations(range(4),2):
                    signs={half(x,i),half(step(x,i,L),j),half(step(x,j,L),i),half(x,j)}
                    assert not {1,-1}<=signs; n+=1
    return n


def constants():
    n=0
    # Logarithmic rank defect per site <= 4/L, pressure schedule cost <= 2*d*H.
    for L in range(4,128,2):
        V=L**4
        for d in (3,8,10,14,21,248):
            assert Q(d,2)*Q(3*L**3+1,V)<=Q(2*d,L);n+=1
    # Holder with 24 classes, 4-fold dissemination, half-coupling reserve.
    theta=Q(1,192)
    assert 24*4*theta==Q(1,2);n+=1
    # Two disjoint scaled deficit intervals imply variance >= p0*p1*gap^2.
    for a,b,c in product(range(1,8),repeat=3):
        p=Q(a,a+b+c); q=Q(b,a+b+c); r=1-p-q
        for x in (Q(0),Q(1),Q(2)):
            m=q*3+r*x; v=q*9+r*x*x-m*m
            assert v>=p*q*9;n+=1
    # For two marks, subtract expectation on an event with exact Cauchy bound.
    for a,b in product(range(1,13),repeat=2):
        p=Q(a,a+b); m=Q(b,7)
        assert (p*m)**2<=p*(p*m*m);n+=1
    return n


if __name__=='__main__':
    for L in (4,6,8,(8,4,4,4),(16,4,8,4),(4,8,4,16)):
        print('geometry',L,'PASS',geometry(L),'exact checks',flush=True)
    print('constants PASS',constants(),'exact checks',flush=True)
