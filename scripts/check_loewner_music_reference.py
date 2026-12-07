#!/usr/bin/env python3
"""Exact linked 3:2 beat and original E8 quotient reference controls.
JMD/DASHI; synthetic harmonic carrier, not a measured musical/physical system.
E8 quotient U from exceptional_e8_centralizer_transport.py, sibling PR #1580.
"""
from itertools import product
from collections import defaultdict
from fractions import Fraction as Q
from math import gcd


def mul(x,y):
    a,b=x; c,d=y
    return a*c-b*d,a*d+b*c-b*d


def add(x,y): return x[0]+y[0],x[1]+y[1]
def conj(x): return x[0]-x[1],-x[1]
def norm(x): return x[0]*x[0]-x[0]*x[1]+x[1]*x[1]
def scale(c,x): return c*x[0],c*x[1]


def samples(p,q):
    return tuple(norm(add(p,mul(q,r))) for r in [(1,0),(0,1),(-1,-1)])


def decode(i): return Q(i[0]-i[1],3),Q(i[2]-i[1],3)


def main():
    states=list(product(range(-8,9),repeat=2))
    seen={}
    for z in states:
        p=mul(z,z); q=mul(p,z); beat=mul(q,conj(p))
        assert beat==scale(norm(z)**2,z)
        assert norm(beat)==norm(z)**5
        assert decode(samples(p,q))==beat
        assert seen.setdefault(samples(p,q),z)==z
    count=0
    for p in product(range(-3,4),repeat=2):
        for q in product(range(-3,4),repeat=2):
            assert decode(samples(p,q))==mul(q,conj(p))
            count+=1
    assert len({7*k%12 for k in range(12)})==12
    assert len({(k%3,k%4) for k in range(12)})==12
    assert gcd(2,3)==1 and Q(3,2)**12/Q(2)**7==Q(531441,524288)
    U=((1,2,0,0,0,1,0,1),(0,0,2,2,1,2,1,0),
       (2,2,2,1,0,1,0,0),(0,1,0,1,1,0,0,0))
    fibres=defaultdict(list)
    for x in product(range(3),repeat=8):
        fibres[tuple(sum(a*b for a,b in zip(row,x))%3 for row in U)].append(x)
    assert len(fibres)==81 and all(len(xs)==81 for xs in fibres.values())
    references=0
    for xs in fibres.values():
        # Deterministic signed field; references are delta_i-delta_anchor.
        f=[sum((j+1)*(v-1) for j,v in enumerate(x)) for x in xs]
        S=sum(f); energy=sum(v*v for v in f)
        ds=[]
        for i in range(1,len(f)):
            # Literal intensity difference, with reference energy 2.
            joined=sum((v+(j==i)-(j==0))**2 for j,v in enumerate(f))
            assert joined==energy+2+2*(f[i]-f[0])
            ds.append(Q(joined-energy-2,2))
        anchor=Q(S-sum(ds),len(f))
        assert [anchor]+[anchor+d for d in ds]==f
        references+=len(ds)
    assert references==6480
    print(f'PASS {len(states)} linked 3:2 states; {count} arbitrary harmonic pairs; exact beat readback')
    print(f'PASS {len(fibres)} original E8 fibres; {references} signed reference coordinates; all 6561 field values recovered')
    print('PASS C12 fifth shift, CRT and exact Pythagorean comma')

if __name__=='__main__': main()
