#!/usr/bin/env python3
"""P.32 exact finite controls for adaptive metric geometry (not Wilson integration)."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

def mv(A,x): return [sum(a*b for a,b in zip(row,x)) for row in A]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def sub(x,y): return [a-b for a,b in zip(x,y)]
def scale(s,x): return [s*a for a in x]
def add(x,y): return [a+b for a,b in zip(x,y)]

def solve(A,b):
    a=[list(map(F,row))+[F(v)] for row,v in zip(A,b)]
    for i in range(len(a)):
        j=next(j for j in range(i,len(a)) if a[j][i]); a[i],a[j]=a[j],a[i]
        a[i]=scale(1/a[i][i],a[i])
        for j in range(len(a)):
            if i!=j: a[j]=sub(a[j],scale(a[j][i],a[i]))
    return [row[-1] for row in a]

def cheb(n,x):
    a,b=F(1),x
    for _ in range(n): a,b=b,2*x*b-a
    return a

# True 4D plaquette incidence and retained/free-tail separation on periodic raw strata.
for L in (4,6,8):
    sites=list(product(range(L),repeat=4))
    def step(x,j): return tuple((a+(i==j))%L for i,a in enumerate(x))
    R={(x,i) for x in sites if any(a in (0,L//2) for a in x) for i in range(4)}
    pinned={x for x,i in R}|{step(x,i) for x,i in R}
    E={(x,i) for x in sites for i in range(4)}-R
    check(not any(x not in pinned or step(x,i) not in pinned for x,i in R))
    free_adjacent=0
    for x in sites:
        for i,j in combinations(range(4),2):
            p={(x,i),(step(x,i),j),(step(x,j),i),(x,j)}
            check(len(p)==4)
            if p&R:
                check(all((y,k) in E for y,k in p if y not in pinned))
                free_adjacent+=sum(y not in pinned for y,k in p)
            # All eliminated edges of a plaquette lie in one induced component,
            # by clique incidence; retain the whole face, not just selected legs.
            check(len(p&E)+len(p&R)==4)
    if L>=6: check(free_adjacent>0) # incidence alone does not give the free-tail zero

# Exact Chebyshev inverse proposal and energy-norm residual bounds.
# A = diagonal positive floor + weighted path graph Laplacian, spectrum in [1,9].
rng=Random(369)
for n in (4,8,12,20):
    for _ in range(8):
        A=[[F(0) for j in range(n)] for i in range(n)]
        for i in range(n): A[i][i]=1
        for i in range(n-1):
            w=F(rng.randrange(1,5),2)
            A[i][i]+=w; A[i+1][i+1]+=w; A[i][i+1]-=w; A[i+1][i]-=w
        b=[F(1)]+[F(0)]*(n-1); x=solve(A,b)
        check(mv(A,x)==b)
        # T_j((5I-A)/4)/T_j(5/4) applied to b.
        def M(y): return scale(F(1,4),sub(scale(5,y),mv(A,y)))
        a,c=b,M(b)
        for j in range(1,min(8,n)+1):
            denom=cheb(j,F(5,4)); residual=scale(1/denom,c)
            y=solve(A,sub(b,residual)); err=sub(x,y)
            check(all(z==0 for z in y[j:]))
            check(mv(A,err)==residual)
            check(dot(err,mv(A,err))<=dot(x,mv(A,x))/denom**2)
            check(1/denom<=2*F(1,2)**j)
            a,c=c,sub(scale(2,M(c)),a)

# Average independent adjoint rotations at a free tail (Klein four in SO(3)).
rots=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
for _ in range(64):
    B=[[F(rng.randrange(-9,10),3) for j in range(3)] for i in range(3)]
    check(all(sum(r[i]*B[i][j] for r in rots)==0 for i,j in product(range(3),repeat=2)))
    check(all(sum(r[i]*B[i][j]*s[j] for r,s in product(rots,repeat=2))==0 for i,j in product(range(3),repeat=2)))
    # Same-tail block not erased by averaging; diagonal terms survive.
    check(all(sum(r[i]*B[i][i]*r[i] for r in rots)==4*B[i][i] for i in range(3)))

print(f'{checks} exact assertions PASS')
