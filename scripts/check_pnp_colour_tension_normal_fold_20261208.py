"""Johl Brown / DASHI: original graph-colouring cycle source for the existing
F3 collective-normal fold. Classical nowhere-zero tension correspondence.
A refusal is UNKNOWN, never a zero count. The count is not a PC3 derivation.
"""
from itertools import product, combinations
from check_pnp_f3_normal_fold import normal_fold


def cycle_source(n, edges):
    edges=tuple(edges)
    if not isinstance(n,int) or n<1 or not all(isinstance(u,int) and isinstance(v,int) and 0<=u<n and 0<=v<n and u!=v for u,v in edges):
        raise ValueError("invalid loopless graph")
    m=len(edges); adj=[[] for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        adj[u].append((v,i,1));adj[v].append((u,i,-1))
    paths={};tree=set();roots=[]
    for root in range(n):
        if root in paths:continue
        roots.append(root);paths[root]=(0,)*m;stack=[root]
        while stack:
            u=stack.pop()
            for v,i,sign in adj[u]:
                if v in paths:continue
                p=list(paths[u]);p[i]=sign;paths[v]=tuple(p);tree.add(i);stack.append(v)
    C=[]
    for i,(u,v) in enumerate(edges):
        if i in tree:continue
        C.append(tuple((int(i==j)+paths[u][j]-paths[v][j])%3 for j in range(m)))
    cols=tuple(tuple(row[j] for row in C)+(0,) for j in range(m))
    target=tuple(-sum(row)%3 for row in C)
    return cols,target,len(roots)


def fold_count(n,edges,cap=100000,boundary_width=6):
    edges=tuple(edges)
    cols,target,c=cycle_source(n,edges)
    h,stats=normal_fold((),cols,target,0,range(len(edges)),boundary_width=boundary_width,work_cap=cap)
    if h is None:return None,stats
    assert h[1:]==(0,0)
    return h[0]*3**c,stats


def campaign():
    checked=points=0
    for n in range(1,5):
        E=list(combinations(range(n),2))
        for mask in range(1<<len(E)):
            edges=[e for i,e in enumerate(E) if mask>>i&1]
            brute=sum(all(x[u]!=x[v] for u,v in edges) for x in product(range(3),repeat=n));points+=3**n
            v,stats=fold_count(n,edges)
            assert v==brute,(n,edges,v,brute,stats)
            checked+=1
    c5=[(i,(i+1)%5) for i in range(5)]
    gm=c5+[(u,v+5) for u,v in c5]+[(v,u+5) for u,v in c5]+[(i+5,10) for i in range(5)]
    value,stats=fold_count(11,gm)
    assert value==0
    assert fold_count(11,gm,cap=0)[0] is None
    return dict(graphs=checked,vertex_points=points,GM=dict(count=value,**stats),refusal=1,status="PASS")


if __name__=="__main__":print(campaign())
