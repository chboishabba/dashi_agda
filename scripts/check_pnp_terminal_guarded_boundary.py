#!/usr/bin/env python3
"""Exact guarded relations on connected sources; complete source checks."""
from itertools import product
from fractions import Fraction
from random import Random
from check_pnp_affine_normal_components import canon,satisfies,solve,Budget,Exhausted,split,articulation,pair_separator
from check_pnp_guarded_binary_boundary import binary_relation,implication_point
from check_pnp_signed_moment_filter import verify_source
from check_pnp_reachable_terminal import gate_fixture

def source(k,kind):
    d,F,p,_=gate_fixture(2,1);n=d*k;P=sum(p<<(d*j) for j in range(k))
    H=[tuple((a<<(d*j),b) for a,b in A) for j in range(k) for A in F]
    if kind=='triple':
        for j in range(k):
            for i in range(3):
                hub=1<<(n+i)
                for b in (0,1):
                    a=1<<(d*j+2*i+b);H.append(canon(((hub,b),(a,1^int(bool(P&a))))))
        n+=3
    else:
        E={(j,(j+1)%k) for j in range(k)}
        if kind=='chorded':E|={(j,(j+k//2)%k) for j in range(k)}
        if kind=='petersen':
            assert k==10
            E={(i,(i+1)%5) for i in range(5)}|{(i,i+5) for i in range(5)}|{(i+5,(i+2)%5+5) for i in range(5)}
            assert min(Fraction(sum(bool(x>>i&1)!=bool(x>>j&1) for i,j in E),x.bit_count()) for x in range(1,1<<k) if x.bit_count()<=k//2)==1
        for j,l in sorted(E):
            for u,v in ((0,1),(1,4)):
                a=1<<(d*j+u);b=1<<(d*l+v);H.append(canon(((a,1^int(bool(P&a))),(b,1^int(bool(P&b))))))
    assert satisfies(P,(),H)
    return n,tuple(H)

def main():
    checks=admit=0
    for d in range(1,4):
        for m in range(1<<(1<<d)):
            S={x for x in range(1<<d) if m>>x&1};C=binary_relation(d,S,Budget(100000))
            majority=all(((a&b)|(b&c)|(a&c)) in S for a,b,c in product(S,repeat=3))
            assert (C is not None)==majority
            if C is not None:
                assert all((x in S)==all(any(x>>i&1==b for i,b in c) for c in C) for x in range(1<<d));admit+=1
            checks+=1
    assert (checks,admit)==(276,186)
    rng=Random(3301)
    for n in range(1,9):
        for _ in range(80):
            C=[tuple((rng.randrange(n),rng.randrange(2)) for i in range(rng.randrange(3))) for j in range(rng.randrange(1,20))]
            q=implication_point(n,C,Budget(100000));S=[x for x in range(1<<n) if all(any(x>>i&1==b for i,b in c) for c in C)]
            assert (q is not None)==bool(S) and (q is None or q in S)
    for k,kind in [(k,t) for k in (6,9,12,16) for t in ('triple','cycle','chorded')]+[(10,'petersen')]:
        n,F=source(k,kind)
        if kind=='petersen':
            basis,parts=split(n,F,Budget(1000000));assert len(basis)==n and len(parts)==1
            I,H=parts[0];assert articulation(n,H,Budget(1000000)) is None and pair_separator(n,H,Budget(1000000)) is None
        for guard in (False,True):
            B=Budget(200000);ok=False
            try:
                x=solve(n,(),F,B,guard=guard);ok=x is not None and verify_source(n,(),F,x,B)
            except Exhausted:pass
            if guard and (k!=16 or kind!='triple'):assert ok and B.stats['guarded_boundary_exit']
            if not guard:assert not ok
            print(k,kind,guard,ok,sum(B.stats.values()),flush=True)
    print('PASS',checks,'relations and 640 implication controls',flush=True)
if __name__=='__main__':main()
