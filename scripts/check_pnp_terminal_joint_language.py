#!/usr/bin/env python3
"""Exact joint language, connected non-bijunctive sources and universal clone boundary."""
from itertools import product
from random import Random
from check_pnp_affine_normal_components import canon,satisfies,Budget,Exhausted
from check_pnp_signed_moment_filter import verify_source
from check_pnp_guarded_binary_boundary import binary_relation,guarded_boundary_point
from check_pnp_guarded_relation_consumer import affine_rows,prime_cnf,horn_point,consumer_point,affine_point

def holds(C,x):return all(any(x>>i&1==b for i,b in c) for c in C)

def test_relations():
    cnt=aff=horn=nonbin=0
    for d in range(1,4):
        for m in range(1<<(1<<d)):
            S={x for x in range(1<<d) if m>>x&1};B=Budget(10**7)
            A=affine_rows(d,S,B)
            if A is not None:
                assert {x for x in range(1<<d) if satisfies(x,A,())}==S;aff+=1
            assert (A is not None)==(bool(S) and all(a^b^c in S for a,b,c in product(S,repeat=3)))
            C=prime_cnf(d,S,B);assert {x for x in range(1<<d) if holds(C,x)}==S
            for c in C:
                for i in range(len(c)):
                    assert any(not holds([c[:i]+c[i+1:]],x) for x in S)
            good=any(all(((a^g)&(b^g))^g in S for a,b in product(S,repeat=2)) for g in range(1<<d))
            y=horn_point(d,C,B)
            assert (y is not None)==(bool(S) and good)
            if y is not None:assert y in S;horn+=1
            E=binary_relation(d,S,B)
            if E is None:nonbin+=1
            q=consumer_point(d,[],[(tuple(range(d)),S,E)],B)
            if q is not None:assert q in S
            cnt+=1
    assert (cnt,aff,horn,nonbin)==(276,65,259,90)
    print('relation controls',cnt,aff,horn,nonbin,flush=True)

def relation_source(k,kind):
    rng=Random(34+k);g=[rng.randrange(8) for i in range(k)]
    base={0,3,5,6} if kind=='affine' else {0,1,2,7}
    P=sum(x<<(3*j) for j,x in enumerate(g));F=[]
    for j in range(k):
        S={x^g[j] for x in base}
        for x in range(8):
            if x not in S:F.append(canon((1<<(3*j+i),x>>i&1) for i in range(3)))
    for j in range(k):
        for l in {(j+1)%k,(j+k//2)%k}:
            for u,v in ((0,1),(1,2),(2,0)):
                a=3*j+u;b=3*l+v
                for x in (0,1):F.append(canon(((1<<a,x^(P>>a&1)),(1<<b,1^x^(P>>b&1)))))
    assert satisfies(P,(),F)
    return 3*k,tuple(F)

def test_source():
    for kind in ('affine','horn'):
        for k in (6,12,24,48):
            n,F=relation_source(k,kind);B=Budget(10**8);x=guarded_boundary_point(n,F,B)
            assert x is not None and verify_source(n,(),F,x,B)
            print(kind,k,n,len(F),sum(B.stats.values()),B.stats['guard_affine_exit'],B.stats['guard_horn_exit'],B.stats['guard_constant_exit'],flush=True)
            assert B.stats['guard_affine_exit' if kind=='affine' else 'guard_horn_exit']==1
    P=(0,1,2);S={1,2,4,7};E=binary_relation(3,S,Budget(10000));C=[((i,0),(j,0)) for i,j in ((0,1),(0,2),(1,2))]
    assert {x for x in S if holds(C,x)}=={1,2,4}
    assert consumer_point(3,C,[(P,S,E)],Budget(100000),rechart=False) is None
    assert consumer_point(3,C,[(P,S,E)],Budget(100000)) in {1,2,4}
    S={1,2,3,4,5,6};E=binary_relation(3,S,Budget(10000))
    assert consumer_point(3,[],[(P,S,E)],Budget(100000)) is None
    print('mixed language reopening and full-rank refusal PASS')

def clone_source(n,F):
    """Each 3-CNF clause gets three occurrence coordinates; equality bridges."""
    if any(not c or len(c)>3 for c in F):raise ValueError('nonempty <=3 clauses required')
    N=n+3*len(F);H=[]
    for j,c in enumerate(F):
        c=tuple(c)+tuple(c[-1:]*(3-len(c)))
        V=[n+3*j+i for i in range(3)]
        H.append(canon((1<<v,1^b) for v,(_,b) in zip(V,c)))
        for v,(i,b) in zip(V,c):
            for t in (0,1):H.append(canon(((1<<i,t),(1<<v,t^1))))
    return N,tuple(H)

def test_clone():
    rng=Random(3401);checks=0
    for n in range(1,7):
        for _ in range(30):
            F=tuple(tuple((rng.randrange(n),rng.randrange(2)) for i in range(rng.randrange(1,4))) for j in range(rng.randrange(1,8)))
            N,H=clone_source(n,F)
            for x in range(1<<n):
                y=x
                for j,c in enumerate(F):
                    c=c+c[-1:]*(3-len(c))
                    for t,(i,b) in enumerate(c):y|=((x>>i)&1)<<(n+3*j+t)
                assert satisfies(y,(),H)==holds(F,x);checks+=1
            if N<=12:
                for y in range(1<<N):
                    if satisfies(y,(),H):assert holds(F,y&((1<<n)-1))
    assert checks==3780
    print('clone checks',checks,flush=True)

def test_sparse():
    rng=Random(3402);checks=0
    for n in range(1,10):
        for _ in range(100):
            R=[(rng.randrange(1<<n),rng.randrange(2)) for j in range(rng.randrange(2*n+1))];A=canon(R)
            x=affine_point(n,R,Budget(10**7));assert (x is None)==(A is None)
            if x is not None:assert satisfies(x,R,())
            checks+=1
    assert checks==900
    print('sparse affine checks',checks,flush=True)

if __name__=='__main__':test_relations();test_source();test_clone();test_sparse()
