from itertools import combinations, product
from collections import Counter

def relation(n,edges):
    R=set()
    for x in product(range(3),repeat=n):
        if all(x[u]!=x[v] for u,v in edges):R.add(x[:2])
    return R

counts=Counter(); cases=points=0
for n in range(2,6):
    P=list(combinations(range(n),2))
    for mask in range(1<<len(P)):
        E=[e for i,e in enumerate(P) if mask>>i&1];R=relation(n,E)
        T={(a,b) for a,b in product(range(3),repeat=2) if ((0,0) if a==b else (0,1)) in R}
        assert R==T
        counts[int((0,0) in R)+2*int((0,1) in R)]+=1
        cases+=1;points+=3**n
for a,b in product(range(3),repeat=2):
    P=(0,0) if a==b else (0,1)
    scale=1 if a==b else (b-a)%3
    f=lambda x:(scale*x+a)%3
    assert tuple(map(f,P))==(a,b)
    assert len({f(x) for x in range(3)})==3
orbits=[set(),{(a,a) for a in range(3)},{(a,b) for a,b in product(range(3),repeat=2) if a!=b},set(product(range(3),repeat=2))]
for i,j in product(range(4),repeat=2):assert orbits[i]&orbits[j]==orbits[i&j]
print(dict(graphs=cases,points=points,orbit_histogram=dict(counts),normalizers=9,gluing=16))
