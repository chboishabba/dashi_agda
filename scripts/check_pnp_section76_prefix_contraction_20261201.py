"""Finite strict-prefix contraction: exact 2-CNF and affine continuations.
No general SAT continuation oracle is treated as unit cost.
"""
from itertools import product
from random import Random
from collections import Counter
import json


def sat(F, x):
    return all(any(x[i] == b for i,b in c) for c in F)


def two_sat(n, F, p, C):
    # Literal vertex 2*i+b; complement xor 1. Pins are unit clauses.
    A=[[] for _ in range(2*n)]
    for c in list(F)+[((i,b),) for i,b in enumerate(p)]:
        if not c: return False
        a=2*c[0][0]+c[0][1]; b=2*c[-1][0]+c[-1][1]
        A[a^1].append(b); A[b^1].append(a); C['implication_edges']+=2
    def reach(a):
        S={a}; Q=[a]
        while Q:
            for b in A[Q.pop()]:
                C['edge_visits']+=1
                if b not in S: S.add(b); Q.append(b)
        return S
    # Mutual reachability test for complementary literals (SCC criterion).
    return all(not (2*i+1 in reach(2*i) and 2*i in reach(2*i+1)) for i in range(n))


def affine(n, rows, p, C):
    B={}
    for a,b in list(rows)+[(1<<i,b) for i,b in enumerate(p)]:
        while a:
            j=a.bit_length()-1
            if j not in B: B[j]=(a,b); break
            q,c=B[j]; a^=q; b^=c; C['row_xors']+=1
        else:
            if b: return False
    return True


def kernel(n, feasible, x):
    # Every digit depends solely on earlier digits, even for dead prefixes.
    return tuple(int(not feasible(x[:i]+(0,))) for i in range(n))


def check(n, sols, oracle, C, exhaustive):
    X=list(product((0,1),repeat=n))
    prefixes={x[:i] for x in X for i in range(n+1)}
    for p in prefixes:
        assert oracle(p)==any(x[:len(p)]==p for x in sols); C['prefix_checks']+=1
    table={x:kernel(n,oracle,x) for x in X}
    # Check triangularity via shared prefixes, avoiding pair enumeration.
    for i in range(n+1):
        seen={}
        for x,y in table.items():
            q=x[:i]; r=y[:min(n,i+1)]
            assert seen.setdefault(q,r)==r; C['contraction_checks']+=1
    starts=X if exhaustive else [X[0], X[-1]]
    ends=set()
    for x in starts:
        for _ in range(n): x=table[x]; C['iterations']+=1
        assert table[x]==x; ends.add(x)
    assert len(ends)==1
    y=ends.pop()
    assert (y in sols)==bool(sols)
    if sols: assert y==min(sols)
    C['sources']+=1; C['sat_sources']+=bool(sols)


def main():
    C=Counter(); rng=Random(369)
    lits=list(product(range(2),(0,1)))
    clauses=[()]+[(x,) for x in lits]+list(product(lits,repeat=2))
    for F in [()]+[(c,) for c in clauses]+list(product(clauses,repeat=2)):
        n=2; X=list(product((0,1),repeat=n)); S=[x for x in X if sat(F,x)]
        check(n,S,lambda p:two_sat(n,F,p,C),C,True)
    for n in (3,4,5,6):
        for _ in range(20):
            F=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,3))) for j in range(rng.randrange(1,3*n+1))]
            S=[x for x in product((0,1),repeat=n) if sat(F,x)]
            check(n,S,lambda p:two_sat(n,F,p,C),C,False)
        for _ in range(20):
            R=[(rng.randrange(1<<n),rng.randrange(2)) for j in range(rng.randrange(1,2*n+1))]
            S=[x for x in product((0,1),repeat=n) if all(sum(x[i] for i in range(n) if a>>i&1)%2==b for a,b in R)]
            check(n,S,lambda p:affine(n,R,p,C),C,False)
    # Residual index codec and displacement. Obligation identities are fixed.
    for m in range(1,10):
        for e in product((0,1),repeat=m):
            r=sum(v*3**i for i,v in enumerate(e)); q=r
            assert tuple((r//3**i)%3 for i in range(m))==e
            if r:
                j=0
                while q%3==0: q//=3; j+=1
                assert j==e.index(1)
                assert 3*r%(3**(j+1))==0 and (3*r)%(3**(j+2))!=0
            assert (r==0)==(sum(e)==0); C['codec_checks']+=1
    # Same current residual, different response to the same original-coordinate action.
    F=[((0,1),(1,1))]; x=(1,0); y=(0,1)
    assert sat(F,x) and sat(F,y) and not sat(F,(0,0)) and sat(F,(1,1))
    # Every clause individually has a possible completion, yet prefix x0=0 is dead.
    F=[((0,1),(1,a),(2,b)) for a,b in product((0,1),repeat=2)]
    assert all(any(sat([c],(0,a,b)) for a,b in product((0,1),repeat=2)) for c in F)
    assert not any(sat(F,(0,a,b)) for a,b in product((0,1),repeat=2)) and sat(F,(1,0,0))
    C['negative_controls']=2
    print(json.dumps(dict(status='PASS',stats=dict(C)),sort_keys=True))


if __name__=='__main__': main()
