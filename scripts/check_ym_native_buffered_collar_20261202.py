#!/usr/bin/env python3
"""Finite geometry and exact algebra controls for buffered collar comparison."""
from itertools import product
from fractions import Fraction as Q
from random import Random
from collections import Counter

def dist(x,y,M):
    return max(min((a-b)%M,(b-a)%M) for a,b in zip(x,y))

def ball(x,r,M):
    return {tuple((a+b)%M for a,b in zip(x,z))
            for z in product(range(-r,r+1),repeat=4)}

def geometry():
    rng=Random(20261202); n=0
    for M in (2,3,4,5,7):
        roots=list(product(range(M),repeat=4)); o=(0,)*4
        counts=Counter(dist(o,x,M) for x in roots)
        for r in range(M//2+1):
            B=ball(o,r,M)
            assert len(B)==sum(v for k,v in counts.items() if k<=r); n+=1
            assert len(B)<= (2*r+1)**4; n+=1
            assert counts[r]<=80*(r+1)**3; n+=1
            for _ in range(16):
                x,y=rng.choice(roots),rng.choice(roots)
                assert dist(x,y,M)<=dist(x,o,M)+dist(o,y,M);n+=1
                if dist(x,y,M)>2*r:
                    assert not ball(x,r,M)&ball(y,r,M);n+=1
        for r in (1,2):
            marks=set(rng.sample(roots,min(80,len(roots))))
            pending=set(marks); chosen=[]
            while pending:
                x=min(pending);chosen.append(x)
                pending={y for y in pending if dist(x,y,M)>2*r}
            assert len(marks)<=len(chosen)*(4*r+1)**4;n+=1
            assert all(not ball(x,r,M)&ball(y,r,M) for i,x in enumerate(chosen) for y in chosen[i+1:]);n+=1
    return n

def collar():
    rng=Random(7);n=0
    for _ in range(1024):
        a,b=Q(1,384),Q(25)
        delta=a/(4*b)
        D=Q(rng.randrange(1,1000),17)
        T=D*delta*Q(rng.randrange(0,101),100)
        assert a*D-2*b*T>=a*D/2;n+=1
        assert a*D/2>=a*D/4+a*D/4;n+=1
        # Nonnegative combined bad-event probability: condition on W,
        # then sum over assignments of the bad blocks to the two sources.
        q,p=Q(rng.randrange(1,100),100),Q(rng.randrange(1,100),100)
        k=rng.randrange(1,9)
        assert sum(p**len([z for z in bits if z])*q**(k-sum(bits))
                   for bits in product((0,1),repeat=k))==(p+q)**k;n+=1
    return n

if __name__=='__main__':
    g=geometry();c=collar();print('PASS',g,'periodic buffer/packing checks;',c,'exact collar and mixed-event checks; total',g+c)
