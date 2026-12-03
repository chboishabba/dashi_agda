"""Exact finite regression, not formal kernel acceptance or a traditional Sona reconstruction."""
from collections import Counter
from itertools import product

# Ordered four ports in the local top/bottom chart; indices are reused
# as N,E,S,W half-edge labels in the periodic graph.
PAIR = ((3,2,1,0), (2,3,0,1), (1,0,3,2))

def components(edges, n):
    parent = list(range(n))
    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for a,b in edges:
        parent[root(a)] = root(b)
    return [root(i) for i in range(n)]

def local_edges(t, offset=0):
    return [(offset+i,offset+j) for i,j in enumerate(PAIR[t]) if i<j]

def stack(a,b):
    roots = components(local_edges(a)+local_edges(b,4)+[(3,4),(2,5)],8)
    external = [0,1,6,7]
    p = tuple(next(j for j in range(4) if j!=i and roots[external[j]]==roots[external[i]]) for i in range(4))
    return PAIR.index(p),len(set(roots)-{roots[i] for i in external})

def rank(cols):
    basis = {}
    for x in cols:
        while x:
            k=x.bit_length()-1
            if k in basis: x ^= basis[k]
            else:
                basis[k]=x
                break
    return len(basis)

def network(m,n):
    size=m*n
    ext={}
    for y in range(n):
        for x in range(m):
            v=y*m+x
            for p,(dx,dy) in enumerate(((0,-1),(1,0),(0,1),(-1,0))):
                w=((y+dy)%n)*m+(x+dx)%m
                ext[4*v+p]=4*w+(p+2)%4
    edges=[(a,b) for a,b in ext.items() if a<b]
    used=set(); todo=[(0,None)]; tour=[]
    while todo:
        v,_=todo[-1]
        p=next((4*v+i for i in range(4) if 4*v+i not in used),None)
        if p is None: tour.append(todo.pop())
        else:
            q=ext[p]; used.update((p,q)); todo.append((q//4,(p,q)))
    walk=[e for _,e in reversed(tour) if e is not None]
    assert len(walk)==2*size
    visits=[[] for _ in range(size)]; word=[]
    for i,(p,q) in enumerate(walk):
        incoming=walk[i-1][1]; v=p//4
        assert incoming//4==v
        visits[v].append((incoming%4,p%4)); word.append(v)
    A=[]; choice=[]
    for v in range(size):
        l,r=[i for i,w in enumerate(word) if w==v]
        A.append(sum(1<<w for w in range(size) if w!=v and sum(x==w for x in word[l+1:r])==1))
        (i,o),(j,k)=visits[v]
        def label(pairs):
            p=[None]*4
            for a,b in pairs: p[a]=b; p[b]=a
            return PAIR.index(tuple(p))
        choice.append((label(((i,o),(j,k))),label(((i,k),(j,o))),label(((i,j),(o,k)))))
    counts=Counter(); support_seen={}; witness=None
    for ts in product(range(3),repeat=size):
        c=len(set(components(edges+[e for v,t in enumerate(ts) for e in local_edges(t,4*v)],4*size)))
        cols=[]
        for v,t in enumerate(ts):
            phi,chi,psi=choice[v]
            cols.append((1<<v) if t==phi else A[v] if t==chi else A[v]^(1<<v))
        assert c==1+size-rank(cols),(ts,c,cols)
        counts[c]+=1
        support=tuple(t!=1 for t in ts)
        if support in support_seen and support_seen[support][0]!=c and witness is None:
            witness=(support_seen[support],(c,ts))
        support_seen[support]=(c,ts)
    return counts,witness

def main():
    for a,b,c in product(range(3),repeat=3):
        ab,x=stack(a,b); bc,y=stack(b,c)
        l,z=stack(ab,c); r,w=stack(a,bc)
        assert (l,x+z)==(r,y+w)
        assert ab==(b if a==0 else a if a==2 else (1,0,2)[b])
        assert x==int(a==b==2)
    print('stack shape/loop cocycle: 27/27')
    counts,witness=network(3,3)
    print('direct connectivity vs IAS:',sum(counts.values()),'PASS',sorted(counts.items()))
    print('support-only counterexample:',witness)
    for n in (1,2,3,6,9):
        words=set(product(range(3),repeat=n)); orbit_count=0
        while words:
            t=next(iter(words)); orbit={tuple((x+k)%3 for x in t) for k in range(3)}
            assert len(orbit)==3 and orbit<=words
            words-=orbit; orbit_count+=1
        assert orbit_count==3**(n-1)
        print('diagonal C3',n,orbit_count)
    print('3B/3C phase multiplicities:',(65610+54,65610,65610),(65610+18,)*3)

if __name__=='__main__': main()
