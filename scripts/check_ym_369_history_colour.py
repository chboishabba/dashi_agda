from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import prod
import hashlib

checks=0

def check(x):
    global checks
    assert x
    checks += 1

# Original periodic positive spatial links. Three orientations, two transverse
# parity branches; the four links of each plaquette have distinct colours.
for L in (4,6,8):
    sites=list(product(range(L),repeat=3))
    def step(x,i): return tuple((t+(j==i))%L for j,t in enumerate(x))
    def colour(x,i): return (i,sum(t for j,t in enumerate(x) if j!=i)%2)
    def rot(x): return (x[2],x[0],x[1])
    for x in sites:
        for i,j in combinations(range(3),2):
            es=((x,i),(step(x,i),j),(step(x,j),i),(x,j))
            check(len({colour(*e) for e in es})==4)
        for i in range(3):
            check(colour(rot(x),(i+1)%3)==((i+1)%3,colour(x,i)[1]))
            for j in range(3):
                check(colour(step(x,j),i)==(i,colour(x,i)[1]^(i!=j)))
    for i in range(3):
        for b in range(2):
            check(sum(colour(x,i)==(i,b) for x in sites)==L**3//2)

# Full nested probability towers with exact original sparse Bernoulli labels.
# Common-level, adaptive all-depth event; no union bound over levels.
rng=Random(369)
for n in range(1,7):
    xs=list(product((0,1),repeat=n))
    for p in (F(1,8),F(1,4)):
        laws=[{x:prod(p if b else 1-p for b in x) for x in xs},
              {x:(p if sum(x)==1 else 1-n*p if sum(x)==0 else F(0)) for x in xs}] if n*p<=1 else [{x:prod(p if b else 1-p for b in x) for x in xs}]
        for mu in laws:
            xs0=[x for x in xs if mu[x]>0]
            check(sum(mu.values())==1)
            for trial in range(12):
                # Random nested partitions, from trivial to full source.
                codes={x:tuple(rng.randrange(2) for _ in range(4)) for x in xs0}
                levels=[{x:codes[x][:j] for x in xs0} for j in range(5)]+[{x:x for x in xs0}]
                qs=[]
                for lev in levels:
                    cells={c:[x for x in xs0 if lev[x]==c] for c in set(lev.values())}
                    qs.append({x:tuple(sum(mu[y]*y[i] for y in cells[lev[x]])/sum(mu[y] for y in cells[lev[x]]) for i in range(n)) for x in xs0})
                for k in range(1,n+1):
                    for I in combinations(range(n),k):
                        check(sum(mu[x] for x in xs0 if all(x[i] for i in I))<=p**k)
                        hit=sum(mu[x] for x in xs0 if any(all(q[x][i]>=F(1,2) for i in I) for q in qs))
                        check(hit**2 <= (4*p*(1-p))**k)
                        # Also bound the larger sum-threshold event, not just all labels.
                        hit2=sum(mu[x] for x in xs0 if any(sum(q[x][i] for i in I)>=F(k,2) for q in qs))
                        check(hit<=hit2 and hit2**2 <= (4*p*(1-p))**k)

# Exact C3 real projectors on signed source coordinates, not a physical gap.
# A real nonconstant C3-invariant symmetric operator with scalar and doublet
# eigenvalues, repeated on two orbit triples, including mixed multiplicities.
def matmul(a,b): return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(a,k): return [[k*x for x in r] for r in a]
def sub(a,b): return add(a,scale(b,-1))
I=[[F(i==j) for j in range(6)] for i in range(6)]
R=[[F(i//3==j//3 and i%3==(j%3+1)%3) for j in range(6)] for i in range(6)]
R2=matmul(R,R)
A=scale(add(add(I,R),R2),F(1,3)); B=sub(I,A)
Z=scale(I,0)
check(matmul(R,R2)==I)
check(matmul(A,A)==A and matmul(B,B)==B and matmul(A,B)==Z)
for _ in range(30):
    X=[[F(rng.randrange(-3,4)) for j in range(6)] for i in range(6)]
    Xt=list(map(list,zip(*X)))
    H=matmul(Xt,X)
    D=scale(add(add(H,matmul(matmul(R,H),R2)),matmul(matmul(R2,H),R)),F(1,3))
    check(matmul(D,R)==matmul(R,D))
    check(matmul(matmul(A,D),B)==Z)
    check(add(matmul(matmul(A,D),A),matmul(matmul(B,D),B))==D)
print(f'{checks} exact assertions PASS (original colour labels, nested sparse posterior, C3 algebra)')
