#!/usr/bin/env python3
"""Section31: actual shared affine normal, bounded original witness recovery."""
from random import Random
from check_pnp_affine_normal_components import (bits,canon,split,articulation,
    satisfies,solve,Budget,Exhausted)
from check_pnp_signed_moment_filter import verify_source,solve as portfolio
from check_pnp_reachable_terminal import gate_fixture

def connected(k):
    d,F,p,_=gate_fixture(2,1);n=d*k+1;z=1<<(n-1)
    H=[tuple((a<<(d*j),b) for a,b in A) for j in range(k) for A in F]
    for j in range(k):
        a=1<<(d*j);b=1<<(d*j+1)
        H.extend([canon(((z,0),(a,1^(p&1)))),canon(((z,1),(b,1^((p>>1)&1))))])
    P=sum(p<<(d*j) for j in range(k));assert satisfies(P,(),H)
    return n,tuple(H),P

def brute_art(n,F):
    adj=[set() for _ in range(n)]
    for A in F:
        mask=0
        for a,b in A:mask|=a
        I=list(bits(mask))
        for i in I:adj[i].update(I)
    def maxpart(j):
        S=set(range(n))-{j};sizes=[]
        while S:
            u=S.pop();Q=[u];size=1
            while Q:
                for v in adj[Q.pop()]&S:S.remove(v);Q.append(v);size+=1
            sizes.append(size)
        return max(sizes,default=0)
    z=min((maxpart(j),j) for j in range(n))
    return z[1] if z[0]<n-1 else None

def main():
    rng=Random(31);checks=0
    for n in range(2,15):
        for _ in range(50):
            scopes=[(1<<i)|(1<<rng.randrange(i)) for i in range(1,n)]
            scopes += [sum(1<<i for i in rng.sample(range(n),rng.randrange(1,min(n,4)+1))) for _ in range(rng.randrange(n))]
            F=tuple(((a,0),) for a in scopes)
            assert articulation(n,F,Budget(100000))==brute_art(n,F);checks+=1
    assert checks==650
    cases=inhabited=0
    for n in range(1,9):
        for _ in range(50):
            p=rng.randrange(1<<n);F=[]
            for j in range(rng.randrange(33,65)):
                I=rng.sample(range(n),rng.randrange(1,min(n,4)+1));v=[rng.randrange(2) for i in I]
                if all((p>>i&1)==b for i,b in zip(I,v)):v[0]^=1
                F.append(canon((1<<i,b) for i,b in zip(I,v)))
            if rng.randrange(2):F.append(())
            t=any(satisfies(x,(),F) for x in range(1<<n))
            x=solve(n,(),F,Budget(10000000),separator=True)
            assert (x is not None)==t
            if x is not None:assert satisfies(x,(),F);inhabited+=1
            cases+=1
    assert (cases,inhabited)==(400,206)
    for k in range(3,13):
        n,F,p=connected(k);basis,parts=split(n,F,Budget(1000000))
        assert len(basis)==n and len(parts)==1
        I,H=parts[0];j=articulation(n,H,Budget(1000000))
        assert j is not None and basis[I[j]]==1<<(n-1)
        for enabled in (False,True):
            B=Budget(200000);status='UNKNOWN'
            try:
                x=solve(n,(),F,B,separator=enabled)
                if x is not None and verify_source(n,(),F,x,B):
                    B.pay('ternary_normal_bypass');status='WITNESS'
            except Exhausted:pass
            if enabled:assert status=='WITNESS' and B.stats['separator_branch']==1
            elif k>=8:assert status=='UNKNOWN'
            print(k,n,len(F),enabled,status,sum(B.stats.values()),B.stats['separator_branch'],flush=True)
        x,stats,done=portfolio(n,(),F,300000,width=4,ternary=True)
        assert done and x is not None and satisfies(x,(),F) and stats['separator_branch']
    print('PASS',checks,cases,inhabited,flush=True)

if __name__=='__main__':main()
