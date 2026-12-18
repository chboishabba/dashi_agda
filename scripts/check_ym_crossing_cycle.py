"""Exact geometry and finite nonabelian checks; not continuous Wilson or kernel acceptance."""
from itertools import product, combinations, permutations
from collections import Counter
from fractions import Fraction as Q

checks=0
def check(v):
    global checks
    assert v
    checks+=1

def add(x,i,s):
    y=list(x); y[i]+=s; return tuple(y)

def edge(a,b): return tuple(sorted((a,b)))

def xor_rank(rows):
    piv={}
    for z in rows:
        while z:
            p=z.bit_length()-1
            if p in piv: z^=piv[p]
            else: piv[p]=z; break
    return len(piv)

# Explicit cell boundary, including singleton dimensions. Nodes are crossing
# edges (open endpoint, outward normal). Verify 2-cell path fillings and
# mod-2 cycle rank. Real/topological proof is in accompanying source.
for n in product(range(1,4),repeat=4):
    Y=list(product(*(range(1,t+1) for t in n)))
    def normals(y):
        return [(i,s) for i in range(4) for s in (-1,1) if y[i]==(1 if s==-1 else n[i])]
    def node(y,d): return (y,d)
    def endpoint(u): return add(u[0],*u[1])
    nodes={node(y,d) for y in Y for d in normals(y)}
    def path(u,v):
        y,d=u; z,e=v
        if d==e: return [endpoint(u),endpoint(v)]
        check(y==z and d[0]!=e[0])
        return [endpoint(u),add(endpoint(u),*e),endpoint(v)]
    E=set(); faces=[]
    for y in Y:
        ds=normals(y)
        for d in ds:
            for j in range(4):
                if j!=d[0] and y[j]<n[j]:
                    E.add(edge(node(y,d),node(add(y,j,1),d)))
            for j,k in combinations([j for j in range(4) if j!=d[0]],2):
                if y[j]<n[j] and y[k]<n[k]:
                    z=add(y,j,1); w=add(y,k,1)
                    faces.append([node(t,d) for t in (y,z,add(z,k,1),w)])
        for d,e in combinations(ds,2):
            if d[0]==e[0]: continue
            E.add(edge(node(y,d),node(y,e)))
            for j in range(4):
                if j not in (d[0],e[0]) and y[j]<n[j]:
                    z=add(y,j,1)
                    faces.append([node(y,d),node(z,d),node(z,e),node(y,e)])
        for ds3 in combinations(ds,3):
            if len({d[0] for d in ds3})==3: faces.append([node(y,d) for d in ds3])
    idx={e:i for i,e in enumerate(sorted(E))}
    masks=[]
    for f in faces:
        mask=0; retained=[]
        for u,v in zip(f,f[1:]+f[:1]):
            check(edge(u,v) in E); mask^=1<<idx[edge(u,v)]
            p=path(u,v); retained.extend(p[:-1])
        for a,b in zip(retained,retained[1:]+retained[:1]):
            check(sum(abs(x-y) for x,y in zip(a,b))==1)
            check(any(not 1<=x<=t for x,t in zip(a,n)))
        masks.append(mask)
    check(xor_rank(masks)==len(E)-len(nodes)+1)
    # Compare the graph with all literal mixed plaquettes, one per edge.
    actual=Counter()
    box=list(product(*(range(0,t+2) for t in n)))
    Yset=set(Y)
    for y in box:
        for i,j in combinations(range(4),2):
            p=[y,add(y,i,1),add(add(y,i,1),j,1),add(y,j,1)]
            if any(any(x<0 or x>t+1 for x,t in zip(a,n)) for a in p): continue
            op=[a in Yset for a in p]
            if sum(op) not in (1,2): continue
            crossing=[]
            for a,b in zip(p,p[1:]+p[:1]):
                if (a in Yset)==(b in Yset): continue
                z,w=(a,b) if a in Yset else (b,a)
                d=next((k,w[k]-z[k]) for k in range(4) if w[k]!=z[k])
                crossing.append(node(z,d))
            check(len(crossing)==2)
            actual[edge(*crossing)]+=1
    check(set(actual)==E and all(c==1 for c in actual.values()))

# Exact S3 finite Haar control of path gauge change and relative holonomies.
G=list(permutations(range(3))); I=tuple(range(3))
def mul(a,b):return tuple(a[b[i]] for i in range(3))
def inv(a):return tuple(a.index(i) for i in range(3))
def word(*xs):
    r=I
    for a in xs:r=mul(r,a)
    return r
def weight(p): return 2+sum(i==v for i,v in enumerate(p))
def part(q):
    total=0
    for u in product(G,repeat=3):
        total+=weight(word(u[0],inv(u[1]),inv(q[0])))*weight(word(u[1],inv(u[2]),inv(q[1])))*weight(word(u[2],inv(u[0]),inv(q[2])))
    return total
for q in product(G,repeat=3):
    # root tree normalization h0=I,h1=q01,h2=q01*q12
    h=(I,q[0],mul(q[0],q[1])); qp=tuple(word(h[i],q[i],inv(h[(i+1)%3])) for i in range(3))
    check(qp[0]==I and qp[1]==I and qp[2]==word(*q))
    check(part(q)==part(qp))
# Noncommuting relative cycles: individual conjugacy classes do not fix product.
a=(1,0,2); b=(0,2,1)
check(weight(mul(a,a))!=weight(mul(a,b)))
print(f'{checks} exact assertions PASS')
