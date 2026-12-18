"""Exact finite tests for periodic frequency contrasts; not Wilson integration."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random
checks=0
def check(b):
    global checks
    assert b
    checks+=1

def cosn(c,n):
    if n==0:return F(1)
    a,b=F(1),c
    for _ in range(1,n):a,b=b,2*c*b-a
    return b

def dd(nodes,values):
    return sum(v/prod(x-y for y in nodes if y!=x) for x,v in zip(nodes,values))

# N divisible by 12: theta in {pi/3,pi/2,2pi/3,pi}, exact rational cosines.
cs=[F(1,2),F(0),F(-1,2),F(-1)]
for N in (12,24,36):
    for a in (F(1),F(1,2),F(1,7)):
        ys=[2*(1-c)/a**2 for c in cs]
        for q in [F(0),F(1),*(F(i,j) for j in range(2,9) for i in range(1,j))]:
            seq=[q**n+q**(N-n) for n in range(N)]
            vals=[a*sum(cosn(c,n)*seq[n] for n in range(N)) for c in cs]
            for c,v in zip(cs,vals):
                check(v==a*(1-q**N)*(1-q*q)/(1-2*q*c+q*q))
            for k in (1,2,3):
                for ids in combinations(range(4),k+1):
                    nodes=[ys[i] for i in ids]; v=[vals[i] for i in ids]
                    contrast=(-1)**k*dd(nodes,v)
                    if 0<q<1:
                        x=(1-q)**2/(a*a*q); nu=(1-q**N)*(1-q*q)/(a*q)
                        check(contrast==nu/prod(x+y for y in nodes))
                        for r in (1,N//2,N-1):
                            check(q**r*nu <= contrast*prod(x+y for y in nodes))
                    else:check(contrast==0)
                    check(contrast>=0)
                    # Change artificial coincidence value; no effect at k>=1.
                    check(dd(nodes,[z+137*a for z in v])==dd(nodes,v))
                    # Removed n=0 value leaves contrast unchanged.
                    nozero=[a*sum(cosn(cs[i],n)*seq[n] for n in range(1,N)) for i in ids]
                    check(dd(nodes,nozero)==dd(nodes,v))
# Arbitrary non-self-adjoint marked kernels on actual disjoint slots.
rng=Random(500)
for _ in range(100):
    N=12;d=3;f=2;L=N*d;a=F(1,7);stride=d*a
    lam=[F(1),F(rng.randrange(2,6),7),F(1,7),F(0)]
    D=[[F(rng.randrange(-3,4),4) for j in lam] for i in lam]
    Z=sum(x**L for x in lam)
    K=[]
    for n in range(1,N):
        r=n*d-f;t=L-n*d-f
        def raw(r,t):return sum(lam[i]**t*lam[j]**r*D[i][j]**2 for i,j in product(range(4),repeat=2))/(2*Z)
        K.append((raw(r,t)+raw(t,r))/2)
    ys=[2*(1-c)/stride**2 for c in cs]
    vals=[stride*sum(cosn(c,n)*K[n-1] for n in range(1,N)) for c in cs]
    for k in (1,2,3):
        nodes=ys[:k+1];actual=(-1)**k*dd(nodes,vals[:k+1]);expected=F(0)
        for i,j in combinations(range(3),2):
            q=(lam[j]/lam[i])**d;A=lam[i]**L*(D[i][j]**2+D[j][i]**2)/(4*Z*(lam[i]*lam[j])**f)
            x=(1-q)**2/(stride**2*q);nu=A*(1-q**N)*(1-q*q)/(stride*q)
            expected+=nu/prod(x+y for y in nodes)
        check(actual==expected);check(actual>=0)
# Exact finite contact row bound under arbitrary signed/complex Fourier profile
# (rational real comparators), and signed contrast budget.
for _ in range(200):
    n=5; A=[[F(rng.randrange(-2,3),4) for j in range(n)] for i in range(n)]
    C=[[sum(A[k][i]*A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    cap=max(sum(abs(x) for x in r) for r in C)
    u=[F(rng.randrange(-3,4),3) for i in range(n)]
    q=sum(u[i]*C[i][j]*u[j] for i,j in product(range(n),repeat=2))
    check(0<=q<=cap*sum(x*x for x in u))
# Geometric moment bound excludes a band strictly below the chosen radius;
# rational comparator including static and high-energy atoms.
for x in (F(1,4),F(1),F(4),F(9)):
    y=F(2);R=F(6)
    for k in range(1,12):
        m=(x+y)**(-k-1)
        check((m<=R**(-k-1))==(x+y>=R))
print(f'{checks} exact assertions PASS')
