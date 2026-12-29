"""JMD five-fraction fixture, one bounded numeric SSP15 step in Conway Life."""
from collections import Counter, defaultdict
from itertools import product
from random import Random
P=(2,3,5,7,11,13,17,19,23,29,31,41,47,59,71)
F=((17,6),(7,13),(5,2),(3,7),(11,5))
G={(1,0),(2,1),(0,2),(1,2),(2,2)}
H={(-x,-y) for x,y in G}
def shift(s,x,y):return {(a+x,b+y) for a,b in s}
def step(s):
    c=Counter((x+i,y+j) for x,y in s for i in (-1,0,1) for j in (-1,0,1) if i or j)
    return {p for p,n in c.items() if n==3 or n==2 and p in s}
def evolve(s,t):
    for _ in range(t):s=step(s)
    return s
def factor(n):
    out=set()
    for i,p in enumerate(P):
        if n%p==0:out.add(i);n//=p
    if n!=1:raise ValueError('outside squarefree SSP15')
    return out
def extend(t,i,b):
    d=dict(t)
    if i in d and d[i]!=b:return None
    d[i]=b;return tuple(sorted(d.items()))
def compile_rules(fractions):
    rules=[(factor(a),factor(b)) for a,b in fractions]
    if any(a&b for a,b in rules):raise ValueError('not reduced')
    rails=defaultdict(set)
    for r,(num,den) in enumerate(rules+[(set(),set())]):
        terms={tuple((i,1) for i in sorted(den))}
        for _,prior in rules[:r]:
            terms={v for t in terms for i in prior if (v:=extend(t,i,0)) is not None}
        for t in terms:
            rails[t].add(('rule',r))
            for i in range(15):
                if i in den:continue
                for b in (0,1):
                    v=extend(t,i,b)
                    if v is None:continue
                    for bit in (0,1):
                        if (b+int(i in num))>>bit&1:rails[v].add((i,bit))
    return tuple((t,tuple(sorted(labels,key=str))) for t,labels in sorted(rails.items()))
def lane(t,bits):
    s=set(G)
    for j,(i,b) in enumerate(t):
        if bits[i]!=b:s.update(shift(H,9+12*j,10+12*j))
    return s
def decode(rails,signals):
    labels={x for (_,ls),yes in zip(rails,signals) if yes for x in ls}
    r=[i for k,i in labels if k=='rule'];assert len(r)==1
    return r[0],tuple(sum((1<<b) for b in (0,1) if (i,b) in labels) for i in range(15))
def literal(bits):
    n=1
    for p,e in zip(P,bits):n*=p**e
    r=next((i for i,(a,b) in enumerate(F) if n%b==0),len(F))
    if r<len(F):a,b=F[r];n=n//b*a
    out=[]
    for p in P:
        e=0
        while n%p==0:n//=p;e+=1
        out.append(e)
    assert n==1
    return r,tuple(out)
def main():
    rails=compile_rules(F);width=max(len(t) for t,_ in rails);ticks=4*(12*width+20);target=shift(G,ticks//4,ticks//4)
    checks=0;table={}
    for w in range(width+1):
        t=tuple((i,1) for i in range(w))
        for bits in product((0,1),repeat=w):
            yes=target<=evolve(lane(t,bits),ticks)
            assert yes==all(bits);table[w,bits]=yes;checks+=1
    rng=Random(369);fixtures=[(0,)*15,(1,)*15]+[tuple(rng.randrange(2) for _ in P) for _ in range(4)]
    pitch=2*ticks+100
    for bits in fixtures:
        s=set()
        for j,(t,_) in enumerate(rails):s.update(shift(lane(t,bits),0,j*pitch))
        end=evolve(s,ticks)
        signals=[shift(target,0,j*pitch)<=end for j in range(len(rails))]
        assert decode(rails,signals)==literal(bits)
    active=sorted(set().union(*(factor(a)|factor(b) for a,b in F)));exhaustive=0
    for b in product((0,1),repeat=len(active)):
        for passive in (0,1):
            bits=[passive]*15
            for i,x in zip(active,b):bits[i]=x
            signals=[table[len(t),tuple(int(bits[i]==v) for i,v in t)] for t,_ in rails]
            assert decode(rails,signals)==literal(bits);exhaustive+=1
    print(dict(rails=len(rails),width=width,ticks=ticks,collision_checks=checks,whole_boards=len(fixtures),factored_cases=exhaustive,active=len(active),pitch=pitch))
if __name__=='__main__':main()
