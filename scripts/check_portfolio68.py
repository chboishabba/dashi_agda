from itertools import product
from random import Random
from fractions import Fraction as Q
r=Random(68)
# Each switch changes actual integer row multiplicities. Local forbidden tuples
# become clauses; existential search here is only the verification oracle.
def clauses(base, diffs):
    n=len(diffs); out=[]
    for j,b in enumerate(base):
        ids=[i for i in range(n) if diffs[i][j]]
        assert len(ids)<=2
        for t in product((0,1),repeat=len(ids)):
            if b+sum(diffs[i][j]*v for i,v in zip(ids,t))!=1:
                out.append(tuple((i,1-v) for i,v in zip(ids,t)))
    return out

def sat(n,cs):
    if () in cs: return None
    g=[[] for _ in range(2*n)]
    for c in cs:
        a,b=(c[0],c[-1]); u=2*a[0]+a[1];v=2*b[0]+b[1]
        g[u^1].append(v);g[v^1].append(u)
    reach=[]
    for i in range(2*n):
        seen={i}; stack=[i]
        while stack:
            for v in g[stack.pop()]:
                if v not in seen:seen.add(v);stack.append(v)
        reach.append(seen)
    if any(2*i+1 in reach[2*i] and 2*i in reach[2*i+1] for i in range(n)):return None
    # Select a sink SCC in the remaining implication DAG, make it true.
    left=set(range(2*n)); truth=set()
    while left:
        u=min(left,key=lambda x:len(reach[x]&left))
        comp={v for v in reach[u]&left if u in reach[v]}
        assert all((reach[v]&left)<=comp for v in comp)
        truth|=comp; left-=comp|{v^1 for v in comp}
    return tuple(int(2*i+1 in truth) for i in range(n))

counts=[0,0,0,0]; hits=0
for _ in range(600):
    n=r.randrange(1,8); m=r.randrange(1,10); base=[r.randrange(4) for _ in range(m)]; d=[[0]*m for _ in range(n)]
    for j in range(m):
        for i in r.sample(range(n),r.randrange(min(n,2)+1)):d[i][j]=r.choice((-2,-1,1,2))
    ok=lambda x:all(b+sum(d[i][j]*x[i] for i in range(n))==1 for j,b in enumerate(base))
    x=sat(n,clauses(base,d)); expected=any(map(ok,product((0,1),repeat=n)))
    assert (x is not None)==expected
    if x is not None:assert ok(x);hits+=1
    counts[0]+=1
# Relative trace on conductor tower: average z->omega^k z, using literal pair rotations.
def rot(a,b,k):
    for _ in range(k%3):a,b=-b,a-b
    return a,b
for _ in range(300):
    L=3**r.randrange(1,5); c=[(r.randrange(-9,10),r.randrange(-9,10)) for _ in range(L)]
    p=[(sum(rot(a,b,k*j)[0] for k in range(3)),sum(rot(a,b,k*j)[1] for k in range(3))) for j,(a,b) in enumerate(c)]
    assert p==[(3*a,3*b) if j%3==0 else (0,0) for j,(a,b) in enumerate(c)]
    norm=lambda seq:sum(a*a-a*b+b*b for a,b in seq)
    assert norm(c)==norm(c[::3])+norm([v for j,v in enumerate(c) if j%3])
    counts[1]+=1
# Exact fixed-bin improvement: local equal-weight optimum is its bin mean.
for _ in range(500):
    f=[Q(r.randrange(11),10) for _ in range(12)]; mean=sum(f)/12
    groups=[f[:4],f[4:8],f[8:]]; means=[sum(g)/len(g) for g in groups]
    obj=lambda a:sum(x*(1-x) for x in a)
    assert 12*mean*(1-mean)-sum(len(g)*y*(1-y) for g,y in zip(groups,means))==sum(len(g)*(y-mean)**2 for g,y in zip(groups,means))
    assert sum(len(g)*y*(1-y)-obj(g) for g,y in zip(groups,means))==sum((x-y)**2 for g,y in zip(groups,means) for x in g)
    counts[2]+=1
# Good-edge form: path graph on three labels; bad row mean reaches 2/3
# if diagonal also counted bad; connected off-diagonal graph still pays differences.
for _ in range(300):
    a,b,c=[Q(r.randrange(-20,21),7) for _ in range(3)]
    good=(a-b)**2+(b-c)**2; full=good+(a-c)**2
    assert 3*good>=full
    counts[3]+=1
print('controls',counts,'total',sum(counts),'SAT witnesses',hits)
