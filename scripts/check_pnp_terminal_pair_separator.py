#!/usr/bin/env python3
"""Two-normal conditioning: original source, exact graph and witness controls."""
from random import Random
from itertools import combinations
from check_pnp_affine_normal_components import (bits,canon,split,articulation,pair_separator,
    satisfies,solve,Budget,Exhausted)
from check_pnp_signed_moment_filter import verify_source
from check_pnp_reachable_terminal import gate_fixture

def double(k):
    d,F,p,_=gate_fixture(2,1);n=d*k+2;z=1<<(n-2);w=1<<(n-1)
    H=[tuple((a<<(d*j),b) for a,b in A) for j in range(k) for A in F]
    for j in range(k):
        for hub,coords in [(z,(0,1)),(w,(2,3))]:
            for b,i in enumerate(coords):H.append(canon(((hub,b),(1<<(d*j+i),1^((p>>i)&1)))))
    P=sum(p<<(d*j) for j in range(k));assert satisfies(P,(),H)
    return n,tuple(H),P

def oracle(n,F,limit=8):
    G=[set() for _ in range(n)]
    for A in F:
        m=0
        for a,b in A:m|=a
        S=set(bits(m))
        for j in S:G[j]|=S
    order=sorted(range(n),key=lambda j:(-len(G[j]),j))[:limit]
    for u,v in combinations(order,2):
        S=set(range(n))-{u,v};sizes=[]
        while S:
            Q=[S.pop()];k=0
            while Q:
                j=Q.pop();k+=1;R=G[j]&S;S-=R;Q+=list(R)
            sizes.append(k)
        if 3*max(sizes,default=0)<=2*(n-2):return u,v
    return None

def main():
    rng=Random(3201);yes=0
    for n in range(4,16):
        for _ in range(50):
            E=[(1<<i)|(1<<((i+1)%n)) for i in range(n)]
            E += [sum(1<<i for i in rng.sample(range(n),rng.randrange(2,min(n,4)+1))) for _ in range(rng.randrange(n))]
            F=tuple(((a,0),) for a in E);q=pair_separator(n,F,Budget(10000000))
            assert q==oracle(n,F);yes+=q is not None
    assert yes==229
    checks=solved=0
    for n in range(4,9):
        for _ in range(40):
            p=rng.randrange(1<<n);F=[]
            for j in range(40):
                I=rng.sample(range(n),rng.randrange(1,min(n,4)+1));v=[rng.randrange(2) for i in I]
                if all((p>>i&1)==b for i,b in zip(I,v)):v[0]^=1
                F.append(canon((1<<i,b) for i,b in zip(I,v)))
            if rng.randrange(2):F.append(())
            t=any(satisfies(x,(),F) for x in range(1<<n));x=solve(n,(),F,Budget(10000000),separator=True,pair=True)
            assert (x is not None)==t
            if x is not None:assert satisfies(x,(),F);solved+=1
            checks+=1
    assert (checks,solved)==(200,84)
    for k in range(6,13):
        n,F,p=double(k);basis,parts=split(n,F,Budget(1000000));assert len(basis)==n and len(parts)==1
        I,H=parts[0];assert articulation(n,H,Budget(1000000)) is None
        J=pair_separator(n,H,Budget(1000000))
        assert set(basis[I[t]] for t in J)=={1<<(n-2),1<<(n-1)}
        for pair in (False,True):
            B=Budget(200000);status='UNKNOWN'
            try:
                y=solve(n,(),F,B,separator=True,pair=pair,guard=False)
                if y is not None and verify_source(n,(),F,y,B):
                    B.pay('ternary_normal_bypass');status='WITNESS'
            except Exhausted:pass
            if pair:assert status=='WITNESS' and B.stats['pair_branch']==1
            elif k>=7:assert status=='UNKNOWN'
            print(k,pair,status,sum(B.stats.values()),flush=True)
        if k in (6,9,12):
            d,_,p0,_=gate_fixture(2,1);w=1<<n
            H=F+tuple(canon(((w,b),(1<<(d*j+4+b),1^((p0>>(4+b))&1)))) for j in range(k) for b in (0,1))
            assert satisfies(p,(),H)
            basis,parts=split(n+1,H,Budget(1000000));assert len(parts)==1 and len(basis)==n+1
            I,G=parts[0]
            assert articulation(n+1,G,Budget(1000000)) is None and pair_separator(n+1,G,Budget(1000000)) is None
    print('PASS: 600 graph, 200 solver and three triple-boundary refusal controls',flush=True)
if __name__=='__main__':main()
