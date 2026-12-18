from itertools import product, permutations

def canon(x):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in x)

A=list(product(range(3),repeat=3))
R=sorted({canon(x) for x in A})
relations=[{x for x in A if m>>R.index(canon(x))&1} for m in range(32)]
loss=[]
for m,S in enumerate(relations):
    pairs=[(0,1),(0,2),(1,2)]
    P=[{(x[i],x[j]) for x in S} for i,j in pairs]
    J={x for x in A if all((x[i],x[j]) in p for (i,j),p in zip(pairs,P))}
    if J!=S:loss.append(m)
    for p in permutations(range(3)):
        assert {tuple(p[i] for i in x) for x in S}==S
assert len(loss)==16
for a,b in product(range(32),repeat=2):
    S={(x[0],y[2]) for x in relations[a] for y in relations[b] if x[1:]==y[:2]}
    T={(x,y) for x,y in product(range(3),repeat=2) if any((x,u,v) in relations[a] and (u,v,y) in relations[b] for u,v in product(range(3),repeat=2))}
    assert S==T
    assert S=={(x,y) for x,y in product(range(3),repeat=2) if ((0,0) if x==y else (0,1)) in S}
for d in range(1,10):
    assert len({canon(x) for x in product(range(3),repeat=d)})==(3**d+3)//6
print(dict(patterns=R,non_pairwise_masks=loss,two_leg_compositions=1024,orbit_counts=[(3**d+3)//6 for d in range(1,10)]))
