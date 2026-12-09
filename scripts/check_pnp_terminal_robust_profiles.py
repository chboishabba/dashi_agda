#!/usr/bin/env python3
"""Exact small ownership-profile family controls; not an MCSP time lower bound."""
from itertools import combinations
from collections import Counter
from check_pnp_terminal_midpoint_family import low_tables
from check_pnp_terminal_epoch_machine import run

def profiles(N,a,q,loss):
    for j in range(q+1):
        for cuts in combinations(range(1,N),j):
            mask=sum((sum(k<=i for k in cuts)%2)<<i for i in range(N))
            L={i%a for i in range(N) if not mask>>i&1};R={i%a for i in range(N) if mask>>i&1}
            if len(L)+len(R)>=2*a-loss:yield cuts,mask,len(L),len(R)

def family(n,k,s,q,loss):
    N=1<<n;a=1<<k;low=low_tables(n,s);allmask=(1<<N)-1
    rep={u:sum(((u>>(i%a))&1)<<i for i in range(N)) for u in range(1<<a)}
    D=[u for u in rep if rep[u] in low];E=set();ps=list(profiles(N,a,q,loss));checks=0
    for cuts,mask,l,r in ps:
        mix=lambda u,v:(rep[u]& (allmask^mask))|(rep[v]&mask)
        C=Counter(mix(u,v) for u in rep for v in rep)
        assert len(C)==1<<(l+r) and set(C.values())=={1<<(2*a-l-r)}
        checks+=sum(C.values())
        for u,v in combinations(D,2):
            if mix(u,v) in low or mix(v,u) in low:E.add((u,v))
    assert len(E)<=sum(len(low)*(1<<(2*a-l-r)) for _,_,l,r in ps)
    best=()
    for m in range(1,len(D)+1):
        z=next((z for z in combinations(D,m) if all((u,v) not in E for u,v in combinations(z,2))),None)
        if z is None:break
        best=z
    highchecks=0;epoch=0
    for u,v in combinations(best,2):
        for cuts,mask,l,r in ps:
            for x,y in ((u,v),(v,u)):
                Z=(rep[x]&(allmask^mask))|(rep[y]&mask)
                assert Z not in low;highchecks+=1
                if n>=3:
                    p=1<<((n-3)//2);start=3*N//8;end=3*N//4
                    if all((Z>>i&1)==(Z>>(start+(i-start)%p)&1) for i in range(start,end)):epoch+=1
    print(n,k,s,q,loss,'profiles',len(ps),'edges',len(E),'family',best,'fibres',checks,'high',highchecks,'epoch_window_periodic',epoch,flush=True)
    return len(ps),checks,highchecks,epoch

def main():
    totals=[0]*4
    for c in [(2,1,1,2,0),(3,2,1,2,0),(3,2,2,2,0),(4,2,3,2,0),(3,2,1,2,1),(4,2,3,2,1),(5,1,1,2,0),(7,2,1,2,0)]:
        for i,x in enumerate(family(*c)):totals[i]+=x
    assert totals==[8390,2036000,240312,93402]
    # Full previously committed 109-state epoch machine, not a new model.
    n=5;N=1<<n;a=2;u=1;v=2
    rep=lambda u:sum(((u>>(i%a))&1)<<i for i in range(N))
    mask=sum(1<<i for i in range(4,8));x,y=rep(u),rep(v);z=(x&(((1<<N)-1)^mask))|(y&mask)
    low=low_tables(n,1);assert x in low and y in low and z not in low
    assert all(run(tuple((t>>i)&1 for i in range(N)))==(True,331) for t in (x,y,z))
    print('epoch counterexample',x,y,z,331,'PASS',totals,flush=True)
if __name__=='__main__':main()
