from itertools import product
from random import Random
from collections import Counter

def canon(x):
    seen={}
    return tuple(seen.setdefault(a,len(seen)) for a in x)

def gadget(A):
    if not A:return 'empty',None
    if any(len(set(t))<=1 for t in A):return 'constant',None
    return 'neq',next((t for t in A if len(set(t))==2),min(A))

def check(A):
    kind,p=gadget(A)
    if kind=='neq':
        for x,y in product(range(3),repeat=2):
            assert any(canon(tuple((x,y,z)[i] for i in p)) in A for z in range(3))==(x!=y)
    return kind

rng=Random(369112); stats=Counter(); onehot=0
for d in range(1,7):
    words=list(product(range(3),repeat=d)); P=sorted(set(map(canon,words)))
    masks=range(1<<len(P)) if d<=3 else [rng.getrandbits(len(P)) for _ in range(256)]+[1<<i for i in range(len(P))]
    for mask in masks:
        A={p for i,p in enumerate(P) if mask>>i&1}; stats[check(A)]+=1
    if d<=4:
        for bits in product(range(8),repeat=d):
            exact=all(b in (1,2,4) for b in bits)
            clauses=all(b and all(not(b>>a&1 and b>>c&1) for a,c in [(0,1),(0,2),(1,2)]) for b in bits)
            assert exact==clauses
            onehot+=1
print(dict(language_cases=dict(stats),onehot_encodings=onehot))
