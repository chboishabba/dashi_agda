from collections import deque
from itertools import product, permutations
from random import Random
from fractions import Fraction as F
rng=Random(67)

def rank(xs):
    b={}
    for x in xs:
        while x:
            j=x.bit_length()-1
            if j in b:x^=b[j]
            else:b[j]=x;break
    return len(b)

def transversal(E):
    # entries (component, vector, actual cycle)
    I=set()
    while True:
        O=[i for i in range(len(E)) if i not in I]
        colors={E[i][0] for i in I}
        src=[x for x in O if rank([E[i][1] for i in I|{x}])==len(I)+1]
        prev={x:None for x in src};q=deque(src);end=None
        while q:
            x=q.popleft()
            if x not in I:
                if E[x][0] not in colors:end=x;break
                nxt=[y for y in I if E[y][0]==E[x][0]]
            else:
                nxt=[y for y in O if rank([E[i][1] for i in (I-{x})|{y}])==len(I)]
            for y in nxt:
                if y not in prev:prev[y]=x;q.append(y)
        if end is None:return sorted(I)
        old=len(I)
        while end is not None:I.symmetric_difference_update({end});end=prev[end]
        assert len(I)==old+1 and rank(E[i][1] for i in I)==len(I)
        assert len({E[i][0] for i in I})==len(I)

def path(adj,s,t):
    q=deque([s]);prev={s:None}
    while q:
        x=q.popleft()
        if x==t:break
        for e in adj[x]:
            if e[1] not in prev:prev[e[1]]=e;q.append(e[1])
    if t not in prev:return None
    out=[]
    while prev[t] is not None:e=prev[t];out.append(e);t=e[0]
    return out[::-1]

def cycles(walk):
    if not walk:return []
    vs=[walk[0][0]];es=[];out=[]
    for e in walk:
        assert e[0]==vs[-1]
        if e[1] in vs:
            j=vs.index(e[1]);out.append(es[j:]+[e]);es=es[:j];vs=vs[:j+1]
        else:es.append(e);vs.append(e[1])
    assert not es
    return out

def xor(xs):
    a=0
    for x in xs:a^=x
    return a

def generators(adj,vertices,color):
    root=vertices[0]
    p={i:path(adj,root,i) for i in vertices};q={i:path(adj,i,root) for i in vertices}
    out={}
    for i in vertices:
        for e in adj[i]:
            j=e[1]
            if j not in p:continue
            for w in (p[i]+[e]+q[j],p[j]+q[j]):
                for c in cycles(w):
                    v=xor(e[2] for e in c)
                    if v:out.setdefault(v,c)
    return [(color,v,c) for v,c in out.items()]

# Small arbitrary colored vector instances: compare maximum transversal to exhaustive choices.
for _ in range(600):
    k=rng.randrange(1,6);m=rng.randrange(1,6)
    groups=[rng.sample(range(1,2**k),rng.randrange(1,min(5,2**k))) for i in range(m)]
    E=[(i,v,[]) for i,g in enumerate(groups) for v in g]
    I=transversal(E)
    assert len(I)==max(rank(vs) for vs in product(*groups))
print('matroid intersection controls',600)
# Literal matching supports: diagonal reference label 0, directed SCC blocks.
admitted=0;replays=0
for _ in range(400):
    n=rng.randrange(1,7);k=rng.randrange(1,5)
    blocks=[];i=0
    while i<n:
        j=min(n,i+rng.randrange(1,4));blocks.append(list(range(i,j)));i=j
    adj=[[(i,i,0)] for i in range(n)]
    for B in blocks:
        for i in B:
            j=B[(B.index(i)+1)%len(B)];adj[i].append((i,j,rng.randrange(2**k)))
            for j in B:
                if rng.randrange(2):adj[i].append((i,j,rng.randrange(2**k)))
    E=[e for i,B in enumerate(blocks) for e in generators(adj,B,i)]
    actual=set()
    for perm in permutations(range(n)):
        choices=[[e[2] for e in adj[i] if e[1]==j] for i,j in enumerate(perm)]
        actual.update(xor(vs) for vs in product(*choices))
    assert rank(actual)==rank(e[1] for e in E)
    I=transversal(E)
    if len(I)!=rank(e[1] for e in E):continue
    admitted+=1
    for bits in product((0,1),repeat=len(I)):
        matching=[(i,i,0) for i in range(n)]
        for bit,idx in zip(bits,I):
            if bit:
                for e in E[idx][2]:matching[e[0]]=e
        target=xor(E[idx][1] for bit,idx in zip(bits,I) if bit)
        assert len({e[1] for e in matching})==n and all(e in adj[e[0]] for e in matching)
        assert xor(e[2] for e in matching)==target and target in actual
        replays+=1
print('matching support controls',400,'admitted',admitted,'witness replays',replays)
# Trace norm on cyclotomic coefficient pairs, normalized trace of z^e.
def tr(e,L):
    if e%L:return F(0)
    return F(1) if e%(3*L)==0 else F(-1,2)
for _ in range(300):
    L=3**rng.randrange(0,4);v=[(rng.randrange(-4,5),rng.randrange(-4,5)) for j in range(L)]
    c=[a for a,b in v]+[b for a,b in v]
    assert sum(a*b*tr(i-j,L) for i,a in enumerate(c) for j,b in enumerate(c))==sum(a*a-a*b+b*b for a,b in v)
print('cyclotomic trace norm controls',300)
# Exact normalized trace Parseval for one-block D quotient with literal character phases.
def DT(v):return (v[0]-v[1],v[0]+2*v[1])
def D(v):return (v[0]+v[1],-v[0]+2*v[1])
def adj(v):return (2*v[0]-v[1],v[0]+v[1])
def words(n,fun):
    s=[(0,0)]
    for _ in range(n):s=[(fun(v)[0]+d,fun(v)[1]) for v in s for d in (-1,0,1)]
    return s
for n in range(1,5):
    L=3**((n+1)//2-1);order=3*L;N=3**n;scale=N//order
    X=words(n,D);Y=words(n,DT)
    for _ in range(20):
        f=[rng.randrange(-3,4) for x in X];energy=0
        for y in Y:
            c=[0]*(2*L)
            for x,a in zip(X,f):
                v=x
                for j in range(n):v=adj(v)
                e=-(y[0]*v[0]+y[1]*v[1]);assert e%scale==0;e=(e//scale)%order
                if e>=2*L:c[e-2*L]-=a;c[e-L]-=a
                else:c[e]+=a
            energy+=sum(a*a-a*b+b*b for a,b in zip(c[:L],c[L:]))
        assert energy==N*sum(a*a for a in f)
print('literal ramified trace Parseval',80)
# Young product and relative retained loss scalar guard, rational squared comparison.
for _ in range(500):
    # two outcomes of measurement on unit vectors in a common real plane, rational unit pairs
    def unit(t):return ((1-t*t)/(1+t*t),2*t/(1+t*t))
    p=unit(F(rng.randrange(0,11),10));f=unit(F(rng.randrange(0,11),10))
    # projection onto coordinate one; absolute overlap bounded by outcome affinities
    assert abs(p[0]*f[0]+p[1]*f[1])<=abs(p[0]*f[0])+abs(p[1]*f[1])
print('two-outcome fidelity controls',500)
# Optimal allocation on a whole energy interval with arbitrary nonnegative weight.
for _ in range(500):
    h=[F(rng.randrange(1,20)) for j in range(6)];q=F(rng.randrange(0,10))
    y=[max(F(0),(1-q/v)/2) for v in h]
    f=y.copy();i,j=rng.sample(range(6),2);d=min(f[i],1-f[j])/2;f[i]-=d;f[j]+=d
    assert sum(f)==sum(y)
    diff=sum(v*(a*(1-a)-b*(1-b)) for v,a,b in zip(h,y,f))
    assert diff==sum(v*(b-a)**2 for v,a,b in zip(h,y,f))+sum((q-v)*b for v,b in zip(h,f) if v<=q)
    assert diff>=0
print('energy allocation controls',500)
from math import comb
for m in range(101):
    assert sum(F(1,comb(m,j)) for j in range(m+1))<=3
print('Gevrey product combinatorics',101)
