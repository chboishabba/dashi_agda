#!/usr/bin/env python3
"""Exhaustive C12 chord consumer audit; JMD/DASHI.
Classical Forte set classes, homometry and cyclic correlations retain credit.
No claim about voicing, temperament, perceptual consonance or kernel checking.
"""
from collections import defaultdict
from itertools import combinations

N = 12
states = [tuple((m >> i) & 1 for i in range(N)) for m in range(1 << N)]
def shift(x,t): return tuple(x[(i-t)%N] for i in range(N))
def inv(x): return tuple(x[-i%N] for i in range(N))
def canon(x): return min(shift(x,t) for t in range(N))
def dihedral(x): return min(canon(x),canon(inv(x)))
def corr(x, offsets):
    return sum(all(x[(i+d)%N] for d in (0,)+offsets) for i in range(N))
def pair(x): return tuple(corr(x,(d,)) for d in range(7))
cubic = list(combinations(range(1,N),2))
quartic = list(combinations(range(1,N),3))
def marg(x):
    return tuple(sum(x[i] for i in range(r,N,3)) for r in range(3))+tuple(sum(x[i] for i in range(r,N,4)) for r in range(4))
def partition(xs,key):
    d=defaultdict(list)
    for x in xs: d[key(x)].append(x)
    return d

def main():
    T=sorted({canon(x) for x in states})
    assert len(T)==352 and len({dihedral(x) for x in states})==224
    assert len({pair(x) for x in states})==201
    assert len({marg(x) for x in states})==1856
    assert len({(marg(x),pair(x)) for x in states})==3152
    rows=[tuple(corr(x,k) for k in cubic) for x in T]
    base=partition(range(len(T)),lambda i:pair(T[i]))
    collisions=[p for v in base.values() for p in combinations(v,2)]
    assert len(collisions)==189
    unresolved=[(i,j) for i,j in collisions if rows[i]==rows[j]]
    assert len(unresolved)==1
    i,j=unresolved[0]
    assert T[i]==canon(tuple(int(k in (0,3,4,5,7,8)) for k in range(12)))
    assert T[j]==canon(tuple(int(k in (0,1,3,4,5,8)) for k in range(12)))
    assert corr(T[i],(1,2,4))!=corr(T[j],(1,2,4))
    assert len({(pair(x),r) for x,r in zip(T,rows)})==351
    assert len({(pair(x),r,tuple(corr(x,k) for k in quartic)) for x,r in zip(T,rows)})==352
    # Exact set cover restricted to cubic coordinates, after retaining pair profile.
    cc=[p for p in collisions if p not in unresolved]
    masks={sum(1<<l for l,(i,j) in enumerate(cc) if rows[i][k]!=rows[j][k]) for k in range(len(cubic))}
    masks.discard(0)
    assert len(masks)==18
    full=(1<<len(cc))-1
    checked=0
    for n in range(1,7):
        for group in combinations(sorted(masks),n):
            u=0
            for mask in group: u|=mask
            assert u!=full
            checked+=1
    assert checked==31179
    chosen=[(9,10),(8,9),(7,8),(6,7),(7,9),(6,10),(5,8)]
    assert len({(pair(x),tuple(corr(x,k) for k in chosen)) for x in T})==351
    assert len({(pair(x),tuple(corr(x,k) for k in chosen),corr(x,(1,2,4))) for x in T})==352
    print("PASS 4096 masks; 352 T; 224 TI; 201 pair; 351 pair+cubic; 352 pair+cubic+quartic")
    print("PASS 189 collision pairs; 31179 cubic subsets excluded; seven cubic plus one quartic suffice")
    print("PASS CRT marginals 1856; marginals plus pair 3152")
    print("exceptional quartic counts",corr(T[i],(1,2,4)),corr(T[j],(1,2,4)))

if __name__ == "__main__": main()
