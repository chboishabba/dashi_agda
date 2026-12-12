"""Source-word guard geometry -> bounded B3/S23, no new transition engine.
Boolean initial exponents; terminal exponents up to len(word)+1.
Original source word/priority retained; no claim of autonomous feedback.
"""
from collections import defaultdict
from itertools import product
from math import prod
from check_ssp15_life_compiler_20261212 import P,F,G,factor,extend,lane,shift,evolve
from ssp15_life_pattern_20261212 import run

def compile_word(fractions,word):
    rules=[(factor(a),factor(b)) for a,b in fractions]
    if not word or any(a&b for a,b in rules):raise ValueError('nonempty reduced word required')
    D=[0]*15;L=[0]*15;boxes=[]
    for r in word:
        if not 0<=r<len(rules):raise ValueError('bad source ordinal')
        num,den=rules[r]
        for i in den:L[i]=max(L[i],1-D[i])
        for _,prior in rules[:r]:boxes.append({i:1-D[i] for i in prior})
        for i in den:D[i]-=1
        for i in num:D[i]+=1
    if any(t>1 for t in L):return D,(),0
    # Restrict each earlier forbidden orthant to the selected region and
    # remove impossible regions and dominated predicates (Boolean ingress).
    ant=[]
    for b in boxes:
        if any(t>1 for t in b.values()):continue
        S=frozenset(i for i,t in b.items() if t>L[i])
        if any(a<=S for a in ant):continue
        ant=[a for a in ant if not S<=a];ant.append(S)
    terms={tuple((i,1) for i,t in enumerate(L) if t==1)}
    for S in ant:terms={v for t in terms for i in S if (v:=extend(t,i,0)) is not None}
    rails=defaultdict(set)
    for t in terms:
        rails[t].add(('admit',0))
        for i,d in enumerate(D):
            for b in (0,1):
                v=extend(t,i,b)
                if v is None:continue
                x=b+d;assert x>=0
                for k in range(x.bit_length()):
                    if x>>k&1:rails[v].add((i,k))
    return D,tuple((t,tuple(sorted(labels,key=str))) for t,labels in sorted(rails.items())),len(ant)

def literal(bits,word):
    n=prod(p**e for p,e in zip(P,bits))
    for r in word:
        j=next((i for i,(a,b) in enumerate(F) if n%b==0),None)
        if j!=r:return None
        a,b=F[r];n=n//b*a
    out=[]
    for p in P:
        e=0
        while n%p==0:n//=p;e+=1
        out.append(e)
    assert n==1
    return tuple(out)

def read(rails,signals):
    labels={x for (_,ls),yes in zip(rails,signals) if yes for x in ls}
    if ('admit',0) not in labels:
        assert not labels;return None
    return tuple(sum(1<<k for j,k in labels if j==i) for i in range(15))

def main():
    active=sorted(set().union(*(factor(a)|factor(b) for a,b in F)))
    checks=boards=0
    for w in ((1,3),(2,4),(0,),(1,3,4)):
        D,R,ant=compile_word(F,w)
        width=max((len(t) for t,_ in R),default=0);ticks=4*(12*width+20);pitch=2*ticks+100;target=shift(G,ticks//4,ticks//4)
        table={}
        for k in range(width+1):
            t=tuple((i,1) for i in range(k))
            for b in product((0,1),repeat=k):
                yes=target<=evolve(lane(t,b),ticks);assert yes==all(b);table[k,b]=yes
        accepted=0
        for b in product((0,1),repeat=len(active)):
            for passive in (0,1):
                x=[passive]*15
                for i,v in zip(active,b):x[i]=v
                signals=[table[len(t),tuple(int(x[i]==v) for i,v in t)] for t,_ in R]
                expected=literal(x,w);assert read(R,signals)==expected;checks+=1;accepted+=expected is not None
        for n in (2,13,6,78):
            x=tuple(int(i in factor(n)) for i in range(15));initial=set()
            for j,(t,_) in enumerate(R):initial.update(shift(lane(t,x),0,j*pitch))
            end,clock,gas,ok=run(initial,ticks,100_000_000);assert ok
            got=read(R,[shift(target,0,j*pitch)<=end for j in range(len(R))]);assert got==literal(x,w);boards+=1
        print(dict(word=w,rails=len(R),retained_forbidden=ant,accepted=accepted,ticks=ticks))
    print(dict(factored_cases=checks,whole_boards=boards))
if __name__=='__main__':main()
