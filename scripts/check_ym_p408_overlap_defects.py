#!/usr/bin/env python3
"""Exact finite checks of conditional-loss defect mixture and periodic overlap.
Not a numerical Wilson or continuum mass-gap test.
Johl Brown/DASHI, ChatGPT-assisted.
"""
from fractions import Fraction as F
from random import Random
from itertools import product
rng = Random(408)
checks = 0

def ck(a,b):
    global checks
    assert a == b, (a,b)
    checks += 1

def loss(mu, f):
    # mu may be a subprobability. This form is homogeneous.
    out=F(0)
    for row in mu:
        m=sum(row)
        if m:
            out+=sum(w*v*v for w,v in zip(row,f))-sum(w*v for w,v in zip(row,f))**2/m
    return out

def mean_var(mu,f):
    w=[sum(row[j] for row in mu) for j in range(len(f))]
    m=sum(w)
    if not m: return F(0)
    return sum(t*v*v for t,v in zip(w,f))-sum(t*v for t,v in zip(w,f))**2/m

def add(a,b): return [[x+y for x,y in zip(ra,rb)] for ra,rb in zip(a,b)]
def cross(a,b,f):
    result=F(0)
    for ra,rb in zip(a,b):
        m,n=sum(ra),sum(rb)
        if m and n:
            v=sum(x*y for x,y in zip(ra,f))/m
            w=sum(x*y for x,y in zip(rb,f))/n
            result+=m*n/(m+n)*(v-w)**2
    return result

def overlap(mu):
    n=len(mu[0]);return [[sum((r[y]*r[z]/sum(r) for r in mu if sum(r)),F(0)) for z in range(n)] for y in range(n)]

def squared(J,f):return sum(J[y][z]*(f[y]-f[z])**2 for y,z in product(range(len(f)),repeat=2))/2

def matmul(A,B):return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def powmat(A,n):
    P=[[F(i==j) for j in range(len(A))] for i in range(len(A))]
    for _ in range(n):P=matmul(P,A)
    return P

for _ in range(240):
    m,n=rng.randint(2,5),rng.randint(2,5)
    a=[[F(rng.randint(0,9),17) for _ in range(n)] for _ in range(m)]
    b=[[F(rng.randint(0,9),19) for _ in range(n)] for _ in range(m)]
    c=add(a,b); f=[F(rng.randint(-9,9),rng.randint(1,7)) for _ in range(n)]
    ck(loss(c,f),loss(a,f)+loss(b,f)+cross(a,b,f))
    ck(loss(c,f)>=loss(a,f),True)
    ck(loss(c,f),squared(overlap(c),f))
    ca=[sum(row[j] for row in a) for j in range(n)]
    cb=[sum(row[j] for row in b) for j in range(n)]
    ck(mean_var(c,f),mean_var(a,f)+mean_var(b,f)+cross([ca],[cb],f))
    # Marked norm defect: original centered f, reference and bad variance.
    total=sum(map(sum,c))
    if total:
        mu=sum(c[i][j]*f[j] for i,j in product(range(m),range(n)))/total
        g=[v-mu for v in f]
        if sum(map(sum,a)):
            defect=sum(b[i][j]*g[j]**2 for i,j in product(range(m),range(n)))
            drift=sum(a[i][j]*g[j] for i,j in product(range(m),range(n)))**2/sum(map(sum,a))
            ck(mean_var(a,f),mean_var(c,f)-defect-drift)
    # Coarse future conditional fibre: split columns into two classes.
    groups=[list(range(0,n,2)),list(range(1,n,2))]
    def fibre(M):return sum(loss([[r[j] for j in group] for r in M],[f[j] for j in group]) for group in groups)
    ck(fibre(c)>=fibre(a),True)
    ck(fibre(c),sum(squared(overlap([[r[j] for j in group] for r in c]),[f[j] for j in group]) for group in groups))

# Periodic pair and conditional two-future overlap with the exact closing arc.
for _ in range(100):
    n=3
    # Positive definite and entrywise positive by Gram construction.
    V=[[F(rng.randint(1,5)) for j in range(n)] for i in range(n)]
    K=matmul(V,list(map(list,zip(*V))))
    b=rng.randint(1,3); M=b+rng.randint(1,4)
    A,C,P=powmat(K,b),powmat(K,M-b),powmat(K,M)
    Z=sum(P[i][i] for i in range(n))
    mu=[[A[i][j]*C[j][i]/Z for j in range(n)] for i in range(n)]
    J=[[sum(A[i][y]*C[y][i]*A[i][z]*C[z][i]/P[i][i] for i in range(n))/Z for z in range(n)] for y in range(n)]
    ck(sum(map(sum,mu)),F(1));ck(J,overlap(mu))
    ck([sum(r) for r in J],[P[i][i]/Z for i in range(n)])
    f=[F(rng.randint(-4,4)) for _ in range(n)]
    ck(squared(J,f),loss(mu,f))

# The opposite futures on one periodic ring are NOT conditionally independent.
# For a positive transfer and 2b<=M their closing covariance is nonnegative.
for _ in range(100):
    n=3
    V=[[F(rng.randint(1,5)) for j in range(n)] for i in range(n)]
    K=matmul(V,list(map(list,zip(*V))))
    b=rng.randint(1,3); M=2*b+rng.randint(1,4)
    A,C,P=powmat(K,b),powmat(K,M-b),powmat(K,M)
    T=powmat(K,M-2*b); A2=powmat(K,2*b)
    Z=sum(P[i][i] for i in range(n))
    mu=[[A[i][j]*C[j][i]/Z for j in range(n)] for i in range(n)]
    f=[F(rng.randint(-4,4)) for _ in range(n)]
    C0=sum(P[i][i]*f[i]**2 for i in range(n))/Z
    C2=sum(A2[i][j]*T[j][i]*f[i]*f[j] for i,j in product(range(n),repeat=2))/Z
    closing=F(0)
    for i in range(n):
        g=sum(A[i][j]*C[j][i]*f[j] for j in range(n))/P[i][i]
        q=sum(A[i][y]*T[y][z]*A[z][i]*(f[y]-g)*(f[z]-g) for y,z in product(range(n),repeat=2))/Z
        ck(q>=0,True);closing+=q
    ck(loss(mu,f),C0-C2+closing)
# Long forward blocks, short return: large conditional loss but small periodic decrement.
for k in (5,10,20):
    lam=F(k-1,k);b=k*k;M=2*b+1
    Cj=lambda j:(lam**j+lam**(M-j))/(1+lam**M)
    E=1-Cj(b)**2;D=1-Cj(2*b)
    ck(E>F(9,10),True);ck(D<F(2,k),True)

# Rare defect mass can carry ALL original centered norm.
for k in (10,100,1000,10000):
    a=[[F(k-1,k),F(0)],[F(0),F(0)]]
    b=[[F(0),F(0)],[F(0),F(1,k)]]
    f=[F(0),F(k)]
    ck(mean_var(a,f),F(0));ck(mean_var(add(a,b),f),F(k-1))
    ck(loss(add(a,b),f),F(0))
print(f'PASS {checks} exact rational assertions (defect mixture, coarse fibres, periodic overlap/closing covariance, norm-concentration obstruction)')
