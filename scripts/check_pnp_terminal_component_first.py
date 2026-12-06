#!/usr/bin/env python3
"""Matched complete-portfolio replay for component-first source acquisition."""
from random import Random
from check_pnp_affine_normal_components import canon,satisfies,Budget,Exhausted,solve as normal_solve
from check_pnp_signed_moment_filter import solve,direct,partial,moment_point,verify_source
from check_pnp_reachable_terminal import gate_fixture

def replicated(k):
    n,F,p,_=gate_fixture(2,1)
    return n*k,tuple(tuple((a<<(n*j),b) for a,b in A) for j in range(k) for A in F),sum(p<<(n*j) for j in range(k))

def old_route(n,F,cap=300000):
    reservation=2*cap//3;B=Budget(reservation)
    try:
        y=normal_solve(n,(),F,B,preflight=False)
        if y is not None:
            B.pay('ternary_normal_original_verify',max(1,n*(1+sum(len(G)+1 for G in F))))
            assert satisfies(y,(),F)
            B.pay('ternary_normal_bypass')
            return y,B.stats,True
    except (Exhausted,RecursionError):pass
    cap-=min(reservation,reservation-B.left);share=cap//2
    x,s,done=direct(n,(),F,share,4,4,False,True);s.update(B.stats)
    if done:return x,s,done
    def consume(n,M,H,B,w):return moment_point(n,M,H,B,min(w,4),4)
    x,t,done=partial(n,(),F,cap-share,point_solver=consume);s.update(t)
    return x,s,done

def main():
    rng=Random(3001);checks=verified=empty=0
    for n in range(1,9):
        for _ in range(50):
            F=tuple(A for i in range(rng.randrange(33,65)) if (A:=canon((rng.randrange(1<<n),rng.randrange(2)) for j in range(rng.randrange(1,n+1)))) is not None)
            expected=any(satisfies(x,(),F) for x in range(1<<n))
            x=normal_solve(n,(),F,Budget(10000000))
            assert (x is not None)==expected
            if x is not None:assert satisfies(x,(),F);verified+=1
            else:empty+=1
            checks+=1
    assert (checks,verified,empty)==(400,22,378)
    rng=Random(3003);checks=0
    for n in range(1,9):
        for _ in range(100):
            F=tuple(A for i in range(rng.randrange(12)) if (A:=canon((rng.randrange(1<<n),rng.randrange(2)) for j in range(rng.randrange(n+1)))) is not None)
            R=tuple((rng.randrange(1<<n),rng.randrange(2)) for j in range(rng.randrange(4)))
            for y in range(1<<n):
                assert verify_source(n,R,F,y,Budget(100000))==satisfies(y,R,F);checks+=1
    assert checks==51000
    print('source and verifier oracle checks PASS',flush=True)
    for k in range(3,13):
        n,F,p=replicated(k);assert satisfies(p,(),F)
        if k<=9:
            old,stats,done=old_route(n,F)
            if k>=6:assert old is None and not done
            print('old',k,old is not None,done,sum(stats.values()),flush=True)
        y,stats,done=solve(n,(),F,300000,width=4,ternary=True)
        assert done and y is not None and satisfies(y,(),F)
        assert stats['component_preflight'] and stats['ternary_normal_bypass']==1
        print('new',k,sum(stats.values()),stats['ternary_normal_original_verify'],flush=True)
    for ni,s in ((2,1),(3,1),(2,2)):
        n,F,p,_=gate_fixture(ni,s);y,stats,done=solve(n,(),F,300000,width=4,ternary=True)
        assert done and y is not None and satisfies(y,(),F)
        print('original gate',ni,s,sum(stats.values()),flush=True)
if __name__=='__main__':main()
