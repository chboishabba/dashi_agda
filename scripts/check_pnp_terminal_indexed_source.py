#!/usr/bin/env python3
"""Original source acquisition and bounded verified bypass; no Clay claim."""
from random import Random
from check_pnp_affine_normal_components import (canon,simplify_scan,simplify_indexed,
    satisfies,Budget,solve as normal_solve)
from check_pnp_signed_moment_filter import solve
from check_pnp_reachable_terminal import gate_fixture

def main():
    rng=Random(29);checks=points=0
    for n in range(1,9):
        for _ in range(80):
            F=tuple(A for i in range(rng.randrange(1,25)) if (A:=canon((rng.randrange(1,1<<n),rng.randrange(2)) for j in range(rng.randrange(1,n+1)))) is not None)
            a=simplify_scan(F,Budget(1000000));b=simplify_indexed(F,Budget(1000000));assert a==b
            checks+=1
            for x in range(1<<n):assert satisfies(x,(),F)==satisfies(x,(),b);points+=1
    assert (checks,points)==(640,40800)
    print('matched source controls',checks,'point comparisons',points,flush=True)
    for ni,s in ((2,1),(3,1),(2,2)):
        n,F,p,target=gate_fixture(ni,s);A=Budget(10000000);B=Budget(10000000)
        H=simplify_indexed(F,B);assert H==simplify_scan(F,A)
        C=Budget(300000);x=normal_solve(n,(),F,C)
        assert x is not None and satisfies(x,(),F)
        y,stats,done=solve(n,(),F,300000,width=4,ternary=True)
        assert done and y is not None and satisfies(y,(),F) and stats['ternary_normal_bypass']==1
        print(dict(source=(ni,s),clauses=len(F),simplified=len(H),scan=sum(A.stats.values()),
            indexed=sum(B.stats.values()),normal_work=sum(C.stats.values()),branches=C.stats['branch'],
            portfolio_work=sum(stats.values()),witness=y),flush=True)

if __name__=='__main__':main()
