"""Budgeted min-fill-shortlist bucket tree for the existing normal-mass ABI.
Primal minor width is a lower bound on primal treewidth only, not normal width.
"""
from heapq import heappush, heappop
from check_pnp_normal_boundary_join import span, intersection


def support(a):
    while a:
        b=a&-a; yield b.bit_length()-1; a^=b


def graph(n, scopes, B):
    G=[set() for _ in range(n)]
    for s in scopes:
        v=tuple(s); B.pay('graph',1+len(v)**2)
        for i in v: G[i].update(j for j in v if j!=i)
    return {i:g for i,g in enumerate(G)}


def order(G,B,shortlist=8):
    """Min-degree heap, exact fill scores among up to 8 lowest-degree nodes."""
    G={i:set(g) for i,g in G.items()}; H=[]; out=[]; width=0
    for i,g in G.items(): heappush(H,(len(g),i))
    while G:
        candidates=[]
        while H and len(candidates)<shortlist:
            d,i=heappop(H); B.pay('heap')
            if i in G and d==len(G[i]) and i not in candidates:candidates.append(i)
        assert candidates
        def score(i):
            v=sorted(G[i]); B.pay('fill_score',1+len(v)**2)
            return (sum(b not in G[a] for k,a in enumerate(v) for b in v[k+1:]),len(v),i)
        i=min(candidates,key=score); v=sorted(G[i]); width=max(width,len(v));out.append(i)
        B.pay('fill',1+len(v)**2)
        for a in v:
            G[a].discard(i);G[a].update(b for b in v if b!=a)
        del G[i]
        for a in set(v)|set(candidates)-{i}:
            if a in G:heappush(H,(len(G[a]),a))
    return out,width


def minor_lower(G,B):
    G={i:set(g) for i,g in G.items()};low=0
    while G:
        B.pay('minor_scan',1+len(G));i=min(G,key=lambda v:(len(G[v]),v));low=max(low,len(G[i]));v=G.pop(i)
        if not v:continue
        j=min(v,key=lambda a:(len(G[a]),a));B.pay('minor_contract',1+len(v)+len(G[j]))
        for a in v:G[a].discard(i)
        G[j].update(v-{j})
        for a in v-{j}:G[a].add(j)
    return low


def sparse_tree(n,F,B):
    """Return exactly the existing (root,boundary,space) interface."""
    m=len(F);full=(1<<m)-1;U={};D={}; scopes=[]
    for f in F:
        a=0
        for r,b in f:a|=r
        scopes.append(set(support(a)))
    G=graph(n,scopes,B);o,_=order(G,B);pos={v:i for i,v in enumerate(o)}
    buckets=[[] for _ in range(n)];roots=[]
    def put(node,s):
        B.pay('bucket',1+len(s));(buckets[min(pos[v] for v in s)] if s else roots).append((node,s))
    def merge(items):
        while len(items)>1:
            nxt=[]
            for j in range(0,len(items),2):
                if j+1==len(items):nxt.append(items[j]);continue
                (a,x),(b,y)=items[j:j+2];B.pay('merge',1+len(x)+len(y));nxt.append(((a[0]|b[0],a,b),x|y))
            items=nxt
        return items[0]
    for j,s in enumerate(scopes):put((1<<j,None,None),s)
    for k,v in enumerate(o):
        if buckets[k]:
            a,s=merge(buckets[k]);put(a,s-{v})
    root,_=merge(roots);assert root[0]==full
    def space(mask):
        if mask not in U:
            ids=tuple(support(mask));B.pay('span',1+sum(len(F[i]) for i in ids));U[mask]=span(a for i in ids for a,b in F[i])
        return U[mask]
    def boundary(mask):
        if mask not in D:
            B.pay('boundary',1+n);D[mask]=intersection(n,space(mask),space(full^mask))
        return D[mask]
    return root,boundary,space
