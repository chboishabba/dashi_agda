"""Johl Brown / DASHI: original graph-colouring cycle source for the existing
F3 collective-normal fold. Classical nowhere-zero tension correspondence.
A refusal is UNKNOWN, never a zero count. The count is not a PC3 derivation.
"""
from itertools import product, combinations
from check_pnp_f3_normal_fold import normal_fold


def cycle_source(n, edges, include_paths=False):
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
    return (cols,target,len(roots),paths) if include_paths else (cols,target,len(roots))


def fold_count(n,edges,cap=100000,boundary_width=6,algebra_cap=None):
    edges=tuple(edges)
    cols,target,c=cycle_source(n,edges)
    h,stats=normal_fold((),cols,target,0,range(len(edges)),boundary_width=boundary_width,work_cap=cap,algebra_cap=algebra_cap)
    if h is None:return None,stats
    assert h[1:]==(0,0)
    return h[0]*3**c,stats



def fold_acquire(n,edges,cap=100000,boundary_width=6,algebra_cap=None):
    """Exact count-guided original witness reopening. One shared fold meter.
    Source chart construction and Python bit/linear-algebra costs are separate.
    """
    if not isinstance(cap,int) or cap<0:raise ValueError("invalid cap")
    edges=tuple(edges)
    cols,target,c,paths=cycle_source(n,edges,True)
    R=tuple(range(len(edges)));work=0;algebra_work=0;calls=0;bits={}
    def query(R,t):
        nonlocal work,algebra_work,calls
        h,stats=normal_fold((),cols,t,0,R,boundary_width=boundary_width,work_cap=cap-work,algebra_cap=None if algebra_cap is None else algebra_cap-algebra_work)
        work+=stats['work'];algebra_work+=stats.get('algebra_work',0);calls+=1
        if h is None:return None
        assert h[1:]==(0,0)
        return h[0]
    count=query(R,target)
    def result(status,**kw):return dict(status=status,work=work,algebra_work=algebra_work,calls=calls,**kw)
    if count is None:return result("UNKNOWN")
    if count==0:return result("EMPTY",count=0)
    original_count=count*3**c
    for i in range(len(edges)):
        R=R[1:]
        z=query(R,target)
        if z is None:return result("UNKNOWN")
        assert 0<=z<=count
        b=int(z==0);bits[i]=b
        if b:target=tuple((a-col)%3 for a,col in zip(target,cols[i][:-1]))
        else:count=z
    assert count==1 and not any(target)
    y=[1+bits[i] for i in range(len(edges))]
    x=[sum(a*b for a,b in zip(paths[v],y))%3 for v in range(n)]
    assert all((x[v]-x[u])%3==y[i] and x[u]!=x[v] for i,(u,v) in enumerate(edges))
    return result("WITNESS",count=original_count,model=x)


def campaign():
    checked=points=witness=empty=meter_refusals=0
    for n in range(1,5):
        E=list(combinations(range(n),2))
        for mask in range(1<<len(E)):
            edges=[e for i,e in enumerate(E) if mask>>i&1]
            brute=sum(all(x[u]!=x[v] for u,v in edges) for x in product(range(3),repeat=n));points+=3**n
            v,stats=fold_count(n,edges)
            assert v==brute,(n,edges,v,brute,stats)
            p,ps=fold_count(n,edges,algebra_cap=10**9)
            assert p==v and ps['work']==stats['work']
            for budget in (0,ps['algebra_work']-1):
                z,zs=fold_count(n,edges,algebra_cap=budget)
                assert z is None and zs['algebra_work']<=budget
                meter_refusals+=1
            a=fold_acquire(n,edges)
            assert a['status']==('WITNESS' if brute else 'EMPTY') and a['count']==brute
            if brute:witness+=1
            else:empty+=1
            checked+=1
    c5=[(i,(i+1)%5) for i in range(5)]
    gm=c5+[(u,v+5) for u,v in c5]+[(v,u+5) for u,v in c5]+[(i+5,10) for i in range(5)]
    value,stats=fold_count(11,gm)
    assert value==0
    assert fold_count(11,gm,cap=0)[0] is None
    assert fold_acquire(11,gm,cap=0)['status']=='UNKNOWN'
    denied=fold_acquire(11,gm,algebra_cap=0)
    assert denied['status']=='UNKNOWN' and denied['algebra_work']==0
    paid=fold_acquire(11,gm,algebra_cap=10**9)
    assert paid['status']=='EMPTY' and paid['algebra_work']>0
    edges=[(u,4+v) for u in range(4) for v in range(4)]
    z,zs=fold_count(8,edges,boundary_width=2)
    assert z is None and zs['reason']=='width'
    z,zs=fold_count(8,edges,boundary_width=8)
    assert z==90
    return dict(meter_refusals=meter_refusals,bipartite_count=z,paid=paid,denied=denied,witness=witness,empty=empty,graphs=checked,vertex_points=points,GM=dict(count=value,**stats),refusal=1,status="PASS")


if __name__=="__main__":print(campaign())
