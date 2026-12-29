"""Independent exact controls; no kernel, universal complexity or physical claim."""
from itertools import combinations, product
from fractions import Fraction as F
import json

def colour(n, edges):
    adj = [set() for _ in range(n)]
    for u,v in edges:
        if u == v: return None
        adj[u].add(v); adj[v].add(u)
    x = [-1]*n
    def visit():
        if -1 not in x: return tuple(x)
        u = max((i for i in range(n) if x[i]<0), key=lambda i: (len({x[j] for j in adj[i] if x[j]>=0}),len(adj[i])))
        for c in range(3):
            if all(x[j]!=c for j in adj[u]):
                x[u]=c
                y=visit()
                if y is not None: return y
        x[u]=-1
        return None
    return visit()

def reduce(n, edges):
    V=set(range(n)); E={tuple(sorted(e)) for e in edges}; log=[]
    while True:
        if any(u==v for u,v in E): return V,E,log
        adj={u:set() for u in V}
        for u,v in E: adj[u].add(v); adj[v].add(u)
        pair=None
        for u,v in sorted(E):
            common=sorted(adj[u]&adj[v])
            if len(common)>=2:
                pair=(u,v,common[0],common[1]); break
        if pair is not None:
            u,v,a,b=pair; log.append(('merge',u,v,a,b))
            E={tuple(sorted((a if i==b else i,a if j==b else j))) for i,j in E}; V.remove(b)
            continue
        low=next((u for u in sorted(V) if len(adj[u])<=2),None)
        if low is None: return V,E,log
        log.append(('peel',low,tuple(sorted(adj[low])))); V.remove(low)
        E={e for e in E if low not in e}

def replay(n, edges, log):
    V=set(range(n)); E={tuple(sorted(e)) for e in edges}
    for step in log:
        if step[0]=='merge':
            _,u,v,a,b=step
            assert len({u,v,a,b})==4 and {u,v,a,b}<=V
            assert all(tuple(sorted(e)) in E for e in [(u,v),(u,a),(v,a),(u,b),(v,b)])
            E={tuple(sorted((a if i==b else i,a if j==b else j))) for i,j in E}; V.remove(b)
        else:
            _,u,ns=step
            assert u in V and len(ns)<=2
            assert set(ns)=={v if u==w else w for w,v in E if u in (w,v)}
            V.remove(u); E={e for e in E if u not in e}
    return V,E

def campaign():
    counts={'graphs':0,'colourable':0,'negative':0,'merges':0,'peels':0,'loop_refusals':0,'nonempty_core':0,'tail_identities':0}
    for n in range(1,7):
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            E=[e for i,e in enumerate(pairs) if (mask>>i)&1]
            original=colour(n,E)
            V,R,log=reduce(n,E)
            assert replay(n,E,log)==(V,R)
            counts['graphs']+=1; counts['merges']+=sum(s[0]=='merge' for s in log); counts['peels']+=sum(s[0]=='peel' for s in log)
            if any(u==v for u,v in R):
                counts['loop_refusals']+=1; reduced=None
            else:
                ids={u:i for i,u in enumerate(sorted(V))}; reduced=colour(len(V),[(ids[u],ids[v]) for u,v in R])
                if V: counts['nonempty_core']+=1
            assert (original is None)==(reduced is None)
            if reduced is None: counts['negative']+=1; continue
            counts['colourable']+=1
            x=dict(zip(sorted(V),reduced))
            for s in reversed(log):
                if s[0]=='merge': x[s[4]]=x[s[3]]
                else: x[s[1]]=next(c for c in range(3) if all(x[v]!=c for v in s[2]))
            assert len(x)==n and all(x[u]!=x[v] for u,v in E)
    c5=[(i,(i+1)%5) for i in range(5)]
    myc=c5+[(i,j+5) for i,j in c5]+[(j,i+5) for i,j in c5]+[(i+5,10) for i in range(5)]
    bip=[(i,j) for i in range(3) for j in range(3,6)]
    for n,E,want in [(11,myc,False),(6,bip,True)]:
        V,R,log=reduce(n,E)
        assert len(V)==n and not log and (colour(n,E) is not None)==want
    counts['irreducible_controls']=2
    def energy(x): return sum(t*t for t in x)/len(x)
    def detail(x):
        m=sum(x)/len(x); return [v-m for v in x]
    fields=[list(map(F,p))*27 for p in product(range(-2,3),repeat=3)]
    for x in fields:
        for y in fields:
            a,b=detail(x),detail(y)
            plus=detail([u+v for u,v in zip(x,y)])
            minus=detail([u-v for u,v in zip(x,y)])
            assert energy(plus)+energy(minus)==2*(energy(a)+energy(b))
            assert energy(minus)<=2*(energy(a)+energy(b))
            counts['tail_identities']+=1
    return counts

if __name__=='__main__': print(json.dumps(campaign(),sort_keys=True))
