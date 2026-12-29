from itertools import combinations, product
from random import Random
rng=Random(408)
checks=0
for n in (2,3,4):
    sites=list(product(range(n),repeat=4)); axes=range(4)
    def shift(x,i):
        y=list(x);y[i]=(y[i]+1)%n;return tuple(y)
    faces=[(x,i,j) for x in sites for i,j in combinations(axes,2)]
    cubes=[]
    for x in sites:
        for i,j,k in combinations(axes,3):
            cubes.append([(x,i,j),(shift(x,k),i,j),(x,i,k),(shift(x,j),i,k),(x,j,k),(shift(x,i),j,k)])
    for seed in range(8):
        e={(x,i):rng.randrange(2) for x in sites for i in axes}
        b={(x,i,j):e[x,i]^e[shift(x,i),j]^e[shift(x,j),i]^e[x,j]^int(seed%2==1 and i==0 and j==1 and x[0]==0 and x[1]==0) for x,i,j in faces}
        adj={p:set() for p in faces if b[p]}
        for c in cubes:
            active=[p for p in c if b[p]];assert len(active)%2==0;checks+=1
            for p in active:adj[p].update(set(active)-{p})
        todo=set(adj);comps=[]
        while todo:
            p=todo.pop(); comp={p};stack=[p]
            while stack:
                for q in adj[stack.pop()] & todo:
                    todo.remove(q);comp.add(q);stack.append(q)
            comps.append(comp)
        odd=[]
        for comp in comps:
            for c in cubes:assert sum(p in comp for p in c)%2==0;checks+=1
            fluxes=[sum(((x,0,1) in comp) for x in sites if x[2:]==(z,t))%2 for z,t in product(range(n),repeat=2)]
            assert len(set(fluxes))==1;checks+=1
            if fluxes[0]:assert len(comp)>=n*n;checks+=1;odd.append(comp)
        assert len(odd)%2==seed%2;checks+=1
print(checks,'exact combinatorial assertions PASS')
