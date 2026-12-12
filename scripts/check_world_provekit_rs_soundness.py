#!/usr/bin/env python3
"""Synthetic classical RS and adaptive-event arithmetic, NOT WHIR security."""
from itertools import product, combinations
from fractions import Fraction
from math import log2

def main():
    p=7
    D=tuple(range(p))
    polys=list(product(range(p),repeat=3))
    words=[tuple(sum(a*x**i for i,a in enumerate(c))%p for x in D) for c in polys]
    md=min(sum(a!=b for a,b in zip(x,y)) for x,y in combinations(words,2))
    print('RS [7,3] pairs',len(words)*(len(words)-1)//2,'minimum distance',md)
    assert md==5
    count=0
    for c,w in zip(polys,words):
        for i,j in combinations(range(p),2):
            r=list(w);r[i]=(r[i]+1)%p;r[j]=(r[j]+2)%p
            assert sum(a!=b for a,b in zip(r,w))==2
            assert all(sum(a!=b for a,b in zip(r,v))>2 for v in words if v!=w)
            count+=1
    print('unique decoding fixtures',count)
    # Synthetic adaptive bad-event tree: three roots determined by past only.
    for q in [5,7,11]:
        k=4
        bad=0
        for path in product(range(q),repeat=k):
            hit=False
            for i,t in enumerate(path):
                r=sum(path[:i])%q
                if t in {r,(r+1)%q,(r+2)%q}:hit=True
            bad+=hit
        assert bad==q**k-(q-3)**k and bad<=3*k*q**(k-1)
        print('adaptive paths',q,q**k,'bad',bad)
    p=2**64-2**32+1
    bn=21888242871839275222246405745257275088548364400416034343698204186575808495617
    for k in [20,30]:
        for name,q in [('Goldilocks',p),('Goldilocks cubic',p**3),('BN254 Fr',bn)]:
            print(k,name,-log2(Fraction(4*k,q)))

if __name__=='__main__':
    main()
