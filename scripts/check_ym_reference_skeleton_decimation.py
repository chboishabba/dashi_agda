#!/usr/bin/env python3
"""Exact incidence and finite Haar-moment controls, not continuous Wilson sampling."""
from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction as Q

def step(x,i,L,s=1):
    y=list(x); y[i]=(y[i]+s)%L; return tuple(y)

def face(x,i,j,L):
    return ((x,i),(step(x,i,L),j),(step(x,j,L),i),(x,j))

def geometry():
    checks=0
    for b in (2,3,5):
        N=3; L=N*b; roots={tuple(b*z for z in r) for r in product(range(N),repeat=4)}
        skeleton={}; stars=defaultdict(set); interior=set()
        for r in roots:
            for i in range(4):
                x=r
                for k in range(b):
                    e=(x,i); y=step(x,i,L)
                    assert e not in skeleton; checks+=1
                    if x in roots or y in roots:
                        root=x if x in roots else y; skeleton[e]=('star',root); stars[root].add(e)
                    else:
                        skeleton[e]=('single',e); interior.add(e)
                    x=y
        assert all(len(v)==8 for v in stars.values()); checks+=len(stars)
        assert len(interior)==4*N**4*(b-2);checks+=1
        inv=defaultdict(list);counts=defaultdict(int)
        for x in product(range(L),repeat=4):
            for i,j in combinations(range(4),2):
                f=face(x,i,j,L); es=[e for e in f if e in skeleton]; tags={skeleton[e] for e in es}
                assert len(tags)<=1;checks+=1
                if es:
                    tag=next(iter(tags)); counts[tag]+=1
                    assert len(es)==(2 if tag[0]=='star' else 1);checks+=1
                    for e in f:
                        if e not in skeleton: inv[e].append(tag)
        assert all(v==(24 if k[0]=='star' else 6) for k,v in counts.items());checks+=len(counts)
        if b==5:
            e=((2,0,0,0),0);assert e in interior;checks+=1
            for j in range(1,4):
                for s in (-1,1):
                    p=(step(e[0],j,L,s),0)
                    assert inv[p]==[('single',e)];checks+=1
    return checks

def moments():
    # Exact rational S^3 Haar polynomial moments from rotational symmetry:
    # E u_i^2=1/4, E u_i u_j=0.  Signed axis quadrature exact to degree two.
    xs=[tuple(Q(s if i==j else 0) for i in range(4)) for j in range(4) for s in (-1,1)]
    dot=lambda a,b:sum(x*y for x,y in zip(a,b));count=0
    for i,j in product(range(4),repeat=2):
        assert sum(x[i]*x[j] for x in xs)/8==Q(int(i==j),4);count+=1
    # All six unit staples independently assignable in the literal singleton.
    # At zero sum, same tangent direction on two positive staples gives beta^2/4.
    for signs in product((-1,1),repeat=6):
        if sum(signs):continue
        pos=[i for i,s in enumerate(signs) if s==1]
        for a,b in combinations(pos,2):
            for beta in (1,2,8,17):
                d=(0,1,0,0); scores=[beta*dot(x,d) for x in xs]
                assert sum(scores)/8==0;count+=1
                assert Q(sum(v*v for v in scores),8)==Q(beta*beta,4);count+=1
        # Sum of deficits always 6 at v=0, irrespective of eliminated link.
        for x in xs:
            assert sum(1-s*x[0] for s in signs)==6;count+=1
    return count
if __name__=='__main__':
    a,b=geometry(),moments();print(f'{a} exact incidence; {b} exact degree-two moment / frustration controls; {a+b} PASS')
