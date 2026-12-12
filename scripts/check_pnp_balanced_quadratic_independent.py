from itertools import product
from random import Random

T=(-1,0,1)
def mod(x): return (x+1)%3-1
def add(x,y): return tuple(mod(a+b) for a,b in zip(x,y))
def scale(a,x): return tuple(mod(a*b) for b in x)
def bil(M,x,y): return mod(sum(x[i]*M[i][j]*y[j] for i in range(len(x)) for j in range(len(y))))
def value(M,l,c,x): return mod(bil(M,x,x)+sum(a*b for a,b in zip(l,x))+c)
rng=Random(369113); cases=points=sections=0
for n in range(1,5):
    W=list(product(T,repeat=n)); zero=(0,)*n
    for _ in range(40):
        M=[]; L=[]; C=[]
        for i in range(1+rng.randrange(4)):
            A=[[rng.choice(T) for j in range(n)] for k in range(n)]
            M.append([[A[i][i] if i==j else mod(A[i][j]+A[j][i]) for j in range(n)] for i in range(n)])
            L.append(tuple(rng.choice(T) for _ in range(n)));C.append(rng.choice(T))
        K={zero}
        for u in W:
            if all(bil(A,u,u)==0 and all(bil(A,u,v)==0 for v in K) for A in M):
                K={add(v,scale(a,u)) for v in K for a in T}
        seen=set()
        for x in W:
            if x in seen:continue
            for u in K:
                y=add(x,u);seen.add(y)
                actual=tuple(value(A,l,c,y) for A,l,c in zip(M,L,C))
                predicted=tuple(mod(value(A,l,c,x)+2*bil(A,x,u)+sum(a*b for a,b in zip(l,u))) for A,l,c in zip(M,L,C))
                assert actual==predicted;points+=1
            sections+=1
        assert seen==set(W);cases+=1
squares=0
for a,b,c,x in product(T,repeat=4):
    if a:
        h=mod(2*a*b);d=mod(h*h-a*c)
        assert (mod(a*x*x+b*x+c)==0)==(mod((x+h)**2)==d)
        squares+=1
anchors=0
for x,t in product(T,repeat=2):
    if t:
        assert any(mod(t*(u+v))==x for u,v in product((-1,1),repeat=2));anchors+=1
graphs=graphpoints=0
for n in range(1,6):
    E=[(i,j) for i in range(n) for j in range(i+1,n)]
    for mask in range(1<<len(E)):
        edges=[e for i,e in enumerate(E) if mask>>i&1];p=list(range(n))
        def root(i):
            while p[i]!=i:i=p[i]
            return i
        for i,j in edges:p[root(i)]=root(j)
        components=len({root(i) for i in range(n)});z=0
        for x in product(T,repeat=n):
            assert all(mod((x[i]-x[j])**2)==0 for i,j in edges)==all(x[i]==x[j] for i,j in edges)
            z+=all(x[i]==x[j] for i,j in edges);graphpoints+=1
        assert z==3**components;graphs+=1
print(dict(systems=cases,points=points,fibres=sections,square_identities=squares,anchors=anchors,graphs=graphs,graphpoints=graphpoints))
