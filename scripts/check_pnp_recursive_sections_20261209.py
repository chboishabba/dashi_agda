from itertools import product
from random import Random
from collections import Counter
from math import prod
rng=Random(142369)

def exact(V,t):
    out=[]
    for bits in product((0,1),repeat=len(V)):
        s=0
        for b,v in zip(bits,V):
            if b:
                if s&v:break
                s|=v
        else:
            if s==t:out.append(bits)
    return out

def hist(V):
    H=Counter()
    for bits in product((0,1),repeat=len(V)):
        s=0
        for b,v in zip(bits,V):
            if b:
                if s&v:break
                s|=v
        else:H[s]+=1
    return H

def recursive(V,t):
    if not t:return 1
    V=tuple(v for v in V if v&t==v)
    groups=Counter(V);union=0;disjoint=True
    for v in groups:
        if union&v:disjoint=False
        union|=v
    if union!=t:return 0
    if disjoint:return prod(groups.values())
    if len(V)<=3:return len(exact(V,t))
    k=len(V)//2;L,R=V[:k],V[k:];H=hist(L);G=hist(R)
    return sum(recursive(L,b)*recursive(R,t^b) for b in H if b&t==b and (t^b) in G)

def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def sub(a,b):return tuple((x-y)%3 for x,y in zip(a,b))
def span(V,m):
    S={(0,)*m}
    for v in V:S={add(x,tuple(k*y%3 for y in v)) for x in S for k in range(3)}
    return S

counts=Counter()
for _ in range(240):
    m=rng.randrange(2,6);n=rng.randrange(2,9);V=tuple(rng.randrange(1,1<<m) for _ in range(n));t=rng.randrange(1,1<<m)
    N=len(exact(V,t));assert recursive(V,t)==N;counts['recursive']+=1
    if N:
        E=tuple(v for v in V if v&t==v);union=0
        for v in E:union|=v
        assert union==t;counts['inhabited_target']+=1
    p=rng.randrange(1,n);U=span([tuple((v>>j)&1 for j in range(m)) for v in V[:p]],m);W=span([tuple((v>>j)&1 for j in range(m)) for v in V[p:]],m)
    D=U&W
    targets=list({add(u,w) for u in U for w in W});t1=rng.choice(targets);t2=rng.choice(targets)
    B1={s for s in U if sub(t1,s) in W};B2={s for s in U if sub(t2,s) in W};b1=min(B1);b2=min(B2)
    assert B1=={add(b1,d) for d in D} and B2=={add(b2,d) for d in D}
    assert {add(b2,sub(s,b1)) for s in B1}==B2;counts['affine_reopen']+=1

for _ in range(1200):
    m=rng.randrange(3,7);n=rng.randrange(3,10);V=tuple(rng.randrange(1,1<<m) for _ in range(n));t=(1<<m)-1
    left=rng.randrange(1,1<<m);right=rng.randrange(0,1<<m)&~left
    if left.bit_count()<=right.bit_count():continue
    if any((v&left).bit_count()>1 for v in V):continue
    outside=[i for i,v in enumerate(V) if v&left and not v&right]
    blocked=[]
    for i in outside:
        possible=[j for j,w in enumerate(V) if j!=i and w&V[i]]
        if not possible:break
        blocked.append(rng.choice(possible))
    else:
        core=set(blocked)
        assert all(not all(bits[j] for j in core) for bits in exact(V,t))
        counts['hall_certificates']+=1
        if core:counts['nonempty_hall_core']+=1
        assert all(i!=j and V[i]&V[j] for i,j in zip(outside,blocked))

for k in range(1,8):
    R=[]
    for i in range(k):
        a,b,c,d=range(4*i,4*i+4);h=4*k
        R.extend([[a,b],[b,c],[c,d],[d,a],[a,b,h]])
    for phase in product((0,1),repeat=k):
        for h in (0,1):
            x=tuple(b for p in phase for b in (p,1-p,p,1-p))+(h,)
            assert all(sum(x[v] for v in row)==1 for row in R)==(h==0)
            counts['cycle_phase_checks']+=1
print(dict(counts))
