#!/usr/bin/env python3
"""Exact small standard-basis midpoint families and original-clock replay.
The asymptotic family uses Shannon-Lupanov, not this finite enumeration.
"""
from itertools import combinations,combinations_with_replacement
from random import Random
from check_pnp_online_work_cut import trace

def low_tables(n,s):
    N=1<<n;mask=(1<<N)-1
    base=frozenset(sum(((x>>j)&1)<<x for x in range(N)) for j in range(n))
    layer={base};low=set(base)
    for _ in range(s):
        nxt=set()
        for V in layer:
            candidates={mask^a for a in V}
            for a,b in combinations_with_replacement(sorted(V),2):candidates.update((a&b,a|b))
            for w in candidates-V:nxt.add(V|{w});low.add(w)
        layer=nxt
    return low

def family(n,k,s):
    N=1<<n;a=1<<k;L=low_tables(n,s);half=N//2
    rep=lambda u:sum(((u>>(i%a))&1)<<i for i in range(half))
    donors={u:rep(u)|(rep(u)<<half) for u in range(1<<a) if rep(u)|(rep(u)<<half) in L}
    def mix(u,v):return rep(u)|(rep(v)<<half)
    edges={(u,v) for u,v in combinations(donors,2) if mix(u,v) in L or mix(v,u) in L}
    best=()
    for m in range(1,len(donors)+1):
        q=next((z for z in combinations(donors,m) if all((u,v) not in edges for u,v in combinations(z,2))),None)
        if q is None:break
        best=q
    assert all(donors[u] in L and donors[v] in L and mix(u,v) not in L and mix(v,u) not in L for u,v in combinations(best,2))
    return L,donors,edges,best,mix

def norm(c):return c[:3]+(tuple(sorted((i,v) for i,v in c[3].items() if v!=2)),)

def main():
    cases=[]
    for n,k,s in [(2,1,1),(3,2,1),(3,2,2),(3,2,3),(4,2,3)]:
        L,D,E,I,mix=family(n,k,s);print('family',n,k,s,len(L),len(D),len(E),I,flush=True);cases.append((n,k,s,L,D,I,mix))
    rng=Random(2901);early=mid=0
    for n,k,s,L,D,I,mix in cases:
        N=1<<n;T=32
        if len(I)<2:continue
        for trial in range(160):
            M={(q,w,a):(rng.choice([-1,-2,0,1,2,3]),rng.randrange(3),rng.randrange(-1,2),bool(rng.randrange(2))) for q in range(4) for w in range(3) for a in range(3)}
            if trial%2==0:
                t=1+trial%4
                M={(q,w,a):((-1 if q==t-1 else q+1),2,0,True) for q in range(4) for w in range(3) for a in range(3)}
            C={u:trace(M,N,D[u],T) for u in I}
            for u,v in combinations(I,2):
                if C[u][-1][0]!=-1 or C[v][-1][0]!=-1:continue
                A,B=C[u],C[v];a=next((i for i,z in enumerate(A) if z[2]>=N//2),None);b=next((i for i,z in enumerate(B) if z[2]>=N//2),None)
                if a is None or b is None:
                    if a is None:assert trace(M,N,mix(u,v),T)[-1][0]==-1
                    else:assert trace(M,N,mix(v,u),T)[-1][0]==-1
                    early+=1;continue
                if norm(A[a])!=norm(B[b]):continue
                if a>b:u,v=v,u;a,b=b,a
                assert trace(M,N,mix(u,v),T)[-1][0]==-1;mid+=1
    print('early',early,'mid',mid,flush=True)
    assert (early,mid)==(12073,53)
    L,D,E,I,mix=family(3,2,1);u,v=8,3;assert u in I and v in I
    N,T=8,10;M={}
    for q in range(3):
        for w in range(3):
            for a in range(3):
                if q==0:z=(1,2,0,False) if a==1 else (2,2,0,True)
                elif q==1:z=(2,2,0,True)
                else:z=(-1,2,0,False) if a==2 else (2,2,0,True)
                M[q,w,a]=z
    X,Y=trace(M,N,D[u],T),trace(M,N,D[v],T)
    a=next(t for t,z in enumerate(X) if z[2]==N//2);b=next(t for t,z in enumerate(Y) if z[2]==N//2)
    assert a<b and norm(X[a])==norm(Y[b]);assert X[-1][0]==Y[-1][0]==-1
    Z=mix(u,v);assert Z not in L and trace(M,N,Z,T)[-1][0]==-1
    print('unequal arrival',u,v,a,b,Z,flush=True)
if __name__=='__main__':main()
