"""Exact finite tests for the C3xC3 original-source square.
Original lattice address geometry plus finite rational probability/transfer
comparators. Not a continuous Wilson integral or mass-gap computation.
"""
from itertools import product, combinations
from fractions import Fraction as Q
import sympy as sp

checks = 0
def check(x):
    global checks
    assert x
    checks += 1

# Original positive spatial link / plaquette geometry under the literal rotation.
for L in (4, 6):
    sites=list(product(range(L),repeat=3))
    def step(x,i): return tuple((t+(j==i))%L for j,t in enumerate(x))
    def rot(x): return (x[2],x[0],x[1])
    def link(e): return rot(e[0]),(e[1]+1)%3
    def colour(e):
        x,i=e; return i,sum(t for j,t in enumerate(x) if j!=i)%2
    for x in sites:
        for i in range(3):
            e=(x,i); check(link(link(link(e)))==e)
            check(colour(link(e))==((i+1)%3,colour(e)[1]))
        for i,j in combinations(range(3),2):
            es={(x,i),(step(x,i),j),(step(x,j),i),(x,j)}
            ii,jj=(i+1)%3,(j+1)%3; y=rot(x)
            target={(y,ii),(step(y,ii),jj),(step(y,jj),ii),(y,jj)}
            check({link(e) for e in es}==target)
            check(len({colour(e) for e in es})==4)

# Cyclotomic arithmetic: a+b*zeta, zeta^2=-1-zeta, exact Q.
def add(a,b): return a[0]+b[0],a[1]+b[1]
def mul(a,b):
    x,y=a; u,v=b; return x*u-y*v,x*v+y*u-y*v
def scale(a,k): return a[0]*k,a[1]*k
def conj(a): return a[0]-a[1],-a[1]
def total(a):
    out=(Q(0),Q(0))
    for x in a: out=add(out,x)
    return out

z=[(Q(1),Q(0)),(Q(0),Q(1)),(Q(-1),Q(-1))]
# A literal C3 x C3 action on a three-replica sample of a 3-state source;
# each spatial rotation shifts every source state. Uniform reference.
states=list(product(range(3),repeat=3)); n=len(states)
idx={x:i for i,x in enumerate(states)}
def rot(x): return tuple((v+1)%3 for v in x)
def cyc(x): return x[1:]+x[:1]
def act(x,a,b):
    for _ in range(a): x=rot(x)
    for _ in range(b): x=cyc(x)
    return x

# Reference normalized weight R and mark M on the same one-copy law.
R=[Q(1),Q(2),Q(4)]; M=[Q(-2),Q(0),Q(3)]
er=sum(R)/3; em=sum(M)/3; cov=sum(r*m for r,m in zip(R,M))/3-er*em

def lift(A,q):
    return [scale(total(scale(z[(-q*j)%3],A[x[j]]) for j in range(3)),Q(1,3)) for x in states]
def proj(v,p):
    return [scale(total(mul(z[(-p*a)%3],v[idx[act(x,a,0)]]) for a in range(3)),Q(1,3)) for x in states]
def inner(a,b): return scale(total(mul(conj(x),y) for x,y in zip(a,b)),Q(1,n))
def sub(a,b): return [add(x,scale(y,-1)) for x,y in zip(a,b)]
# Invariant nested sigma fields: trivial, relative differences modulo 3
# (the partition is permuted by replica cycling), full.
levels=[[0 for x in states],[( (x[1]-x[0])%3,(x[2]-x[0])%3 ) for x in states],states]
def cond(v,codes):
    return [scale(total(v[j] for j,d in enumerate(codes) if d==c),Q(1,codes.count(c))) for c in codes]

pieces=[]
for q in (1,2):
    a,b=lift([r/er for r in R],q),lift(M,q)
    check(inner(a,b)==(cov/(3*er),0))
    check(cond(a,levels[0])==[(0,0)]*n)
    for p in range(3):
        ap,bp=proj(a,p),proj(b,p)
        for x,i in idx.items():
            check(ap[idx[rot(x)]]==mul(z[p],ap[i]))
            check(ap[idx[cyc(x)]]==mul(z[q],ap[i]))
        for l in range(1,len(levels)):
            da=sub(cond(ap,levels[l]),cond(ap,levels[l-1]))
            db=sub(cond(bp,levels[l]),cond(bp,levels[l-1]))
            pieces.append(inner(da,db))
            for k in range(1,len(levels)):
                if k!=l:
                    other=sub(cond(bp,levels[k]),cond(bp,levels[k-1]))
                    check(inner(da,other)==(0,0))
        for r in range(3):
            if r!=p: check(inner(ap,proj(b,r))==(0,0))
check(scale(total(pieces),Q(3,2))==(cov/er,0))

# Full interacting (non-diagonal) finite positive symmetric transfer comparator.
# C3 orbit symmetry, two independent orbit multiplicity types.
I=sp.eye(6); U=sp.zeros(6)
for j in range(6): U[(j//3)*3+(j+1)%3,j]=1
A=sp.Matrix([[1,2,0,1,0,2],[0,2,1,0,1,1],[2,0,1,1,1,0],[1,0,2,2,0,1],[0,1,0,1,3,1],[1,2,1,0,1,2]])
H=A.T*A+I
T=sum((U**j*H*(U.T)**j for j in range(3)),sp.zeros(6))/3
check(T*U==U*T)
P=(I+U+U**2)/3; D=I-P
check(P*P==P and D*D==D and P*D==sp.zeros(6))
for k in range(1,5):
    B=T**k
    check(P*B*D==sp.zeros(6))
    check(P*B*P+D*B*D==B)
print(f'{checks} exact assertions PASS; normalized C3xC3 residual = {cov/er}')
