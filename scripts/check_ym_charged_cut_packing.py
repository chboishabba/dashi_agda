"""Exact finite hypergraph packing and cylinder controls; not a physical gap test."""
from collections import deque
from random import Random
from itertools import product
from fractions import Fraction as Q


def layers(n, rows, F, G):
    d=[None]*n; todo=deque(F)
    for v in F: d[v]=0
    while todo:
        v=todo.popleft()
        for row in rows:
            if v in row:
                for u in row:
                    if d[u] is None: d[u]=d[v]+1; todo.append(u)
    D=min((d[v] for v in G if d[v] is not None),default=None)
    if D is None: return None,[{v for v in range(n) if d[v] is not None}]
    return D,[{v for v in range(n) if d[v] is not None and d[v]<=j} for j in range(D)]


def cross(rows,S):
    return sum(1<<j for j,r in enumerate(rows) if r&S and r-S)


def run():
    rng=Random(20261206); checks=0
    for _ in range(300):
        n=rng.randrange(3,8); rows=[set(rng.sample(range(n),rng.randrange(2,min(4,n)+1))) for _ in range(rng.randrange(1,9))]
        F={0}; G={n-1}; D,ss=layers(n,rows,F,G)
        masks=[cross(rows,S) for S in ss]
        assert all(F<=S and not G&S for S in ss); checks+=1
        assert all(not (a&b) for i,a in enumerate(masks) for b in masks[i+1:]); checks+=1
        cs=set()
        for v in product((0,1),repeat=n-2):
            S=F|{i+1 for i,b in enumerate(v) if b}; cs.add(cross(rows,S))
        if D is None: assert 0 in cs; checks+=1; continue
        assert 0 not in cs; checks+=1
        best={0:0}
        for c in cs:
            for m,k in list(best.items()):
                if not m&c: best[m|c]=max(best.get(m|c,0),k+1)
        assert max(best.values())==D==len(ss); checks+=1
    # A cylinder of four spatial links and L temporal layers. Random spanning
    # trees of the actual cylinder graph; chord projection of its face rows.
    for L in range(1,5):
        edges=[((t,i),(t,(i+1)%4)) for t in range(L+1) for i in range(4)] + [((t,i),(t+1,i)) for t in range(L) for i in range(4)]
        def eid(u,v): return edges.index((u,v)) if (u,v) in edges else edges.index((v,u))
        faces=[{eid((t,i),(t,(i+1)%4)),eid((t+1,i),(t+1,(i+1)%4)),eid((t,i),(t+1,i)),eid((t,(i+1)%4),(t+1,(i+1)%4))} for t in range(L) for i in range(4)]
        for _ in range(100):
            parent={v:v for e in edges for v in e}
            def root(v):
                while parent[v]!=v: v=parent[v]
                return v
            order=list(range(len(edges))); rng.shuffle(order); T=set()
            for j in order:
                u,v=edges[j]; a,b=root(u),root(v)
                if a!=b: parent[a]=b; T.add(j)
            C=[j for j in range(len(edges)) if j not in T]; index={v:i for i,v in enumerate(C)}
            rows=[{index[j] for j in r-T} for r in faces]
            F={index[j] for j in set(range(4))-T}; G={index[j] for j in set(range(4*L,4*L+4))-T}
            assert F and G and not F&G; checks+=1
            D,ss=layers(len(C),rows,F,G)
            assert D is not None and 1<=D<=4*L; checks+=1
            assert all(cross(rows,S) for S in ss); checks+=1
    # Joint numerator cannot be replaced by separate conditional means.
    for k in range(1,21):
        vals=[Q(-k),Q(k)]; mean=sum(vals)/2
        assert sum(x*x for x in vals)/2 != mean*mean; checks+=1
    print(f'{checks} exact assertions PASS')


if __name__=='__main__': run()
