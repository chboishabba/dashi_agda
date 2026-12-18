#!/usr/bin/env python3
"""Exact finite controls for two-ended physical bridge duality and contact removal."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

counts=defaultdict(int)
def check(ok,tag):
    assert ok,tag
    counts[tag]+=1

def dot(x,y): return sum((a*b for a,b in zip(x,y)),F(0))
def matvec(M,x): return [dot(r,x) for r in M]
def solve(M,b):
    A=[list(map(F,r))+[F(v)] for r,v in zip(M,b)]; n=len(A)
    for i in range(n):
        j=next(j for j in range(i,n) if A[j][i]); A[i],A[j]=A[j],A[i]
        s=A[i][i]; A[i]=[v/s for v in A[i]]
        for j in range(n):
            if j!=i:
                s=A[j][i]; A[j]=[a-s*c for a,c in zip(A[j],A[i])]
    return [r[-1] for r in A]

# Positive symmetric two- and three-state transfers; exact original triple law.
Ps=[[[F(1+q,2),F(1-q,2)],[F(1-q,2),F(1+q,2)]] for q in (F(0),F(1,4),F(1,2),F(3,4),F(99,100))]
Ps += [[[F(3,4),F(1,8),F(1,8)],[F(1,8),F(5,8),F(1,4)],[F(1,8),F(1,4),F(5,8)]]]
for P in Ps:
    n=len(P); I=[[F(i==j) for j in range(n)] for i in range(n)]
    P2=[[sum(P[i][k]*P[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    triples=list(product(range(n),repeat=3)); w={ (y,x,z):P[y][x]*P[x][z]/n for y,x,z in triples }
    def pred(f): return {(y,z):sum(P[y][x]*P[x][z]*f[x] for x in range(n))/P2[y][z] for y,z in product(range(n),repeat=2)}
    def rem(f):
        p=pred(f);return {t:f[t[1]]-p[t[0],t[2]] for t in triples}
    def norm(h): return sum(w[t]*h[t]**2 for t in triples)
    def middle(h): return [n*sum(w[t]*h[t] for t in triples if t[1]==x) for x in range(n)]
    R=[[middle(rem([F(i==j) for i in range(n)]))[k] for j in range(n)] for k in range(n)]
    for f0 in product(range(-2,3),repeat=n):
        f=list(map(F,f0)); r=rem(f)
        u=solve([[I[i][j]+P2[i][j] for j in range(n)] for i in range(n)],matvec(P,f))
        lin={ (y,x,z):f[x]-u[y]-u[z] for y,x,z in triples }
        tau=solve([[I[i][j]+P2[i][j] for j in range(n)] for i in range(n)],matvec([[I[i][j]-P2[i][j] for j in range(n)] for i in range(n)],f))
        check(norm(r)<=norm(lin)==dot(f,tau)/n,'predictor')
        if n==2:check(norm(r)==norm(lin),'binary_sharp')
        check(norm(r)==dot(f,matvec(R,f))/n,'bridge_gram')
        for y,z in product(range(n),repeat=2):check(sum(w[y,x,z]*r[y,x,z] for x in range(n))==0,'exterior_zero')
        # Explicit minimal centered lift of any centered middle source.
        m=[v-sum(f)/n for v in f]
        Fsol=solve([[R[i][j]+F(1,n) for j in range(n)] for i in range(n)],m)
        h=rem(Fsol)
        check(middle(h)==m,'lift_exact')
        check(norm(h)==dot(m,Fsol)/n,'lift_cost')
        for z0 in product(range(-1,2),repeat=n):
            zz=list(map(F,z0)); zzr=rem(zz)
            check((dot(m,zz)/n)**2<=norm(h)*dot(zz,matvec(R,zz))/n,'bridge_dual')
            # Add a centered triple function with zero middle conditional mean:
            # projection test using the exact adjoint identity.
            test={t:F(t[0]-t[2])*zz[t[1]] for t in triples}
            check(middle(test)==[0]*n,'antisym_middle')
            check(sum(w[t]*h[t]*test[t] for t in triples)==0,'lift_orthogonality')

# Exact local conditional contact subtraction in a nonproduct periodic law.
N=6; states=list(product((-1,1),repeat=N))
for c in (1,2,5):
    raw={x: F(c)**sum(x[i]==x[(i+1)%N] for i in range(N)) for x in states}; Z=sum(raw.values()); mu={x:v/Z for x,v in raw.items()}
    for B in ((0,),(0,1),(0,2),(5,0)):
        ext=tuple(i for i in range(N) if i not in B)
        def key(x):return tuple(x[i] for i in ext)
        for M in (lambda x:x[0],lambda x:x[0]*x[1],lambda x:sum(x)):
            denom=defaultdict(F);num=defaultdict(F)
            for x in states:denom[key(x)]+=mu[x];num[key(x)]+=mu[x]*M(x)
            h={x:F(M(x))-num[key(x)]/denom[key(x)] for x in states}
            for mask in range(1<<len(ext)):
                test={x:__import__('math').prod(x[i] for j,i in enumerate(ext) if mask>>j&1) for x in states}
                check(sum(mu[x]*h[x]*test[x] for x in states)==0,'contact')
                check(sum(mu[x]*M(x)*test[x] for x in states)==sum(mu[x]*(M(x)-h[x])*test[x] for x in states),'subtraction')
# Sharp scalar comparison and discrete-time spectral upper envelope.
for d in range(2,101):
    for k in range(d+1):
        q=F(k,d); tau=(1-q*q)/(1+q*q)
        check(tau<=F(5,4)*(1-q),'discrete_comparison')
        for n in (0,1,2,5,20):check(q**n*tau<=F(5,4*(n+1)),'discrete_decay')
print('exact bridge controls:',sum(counts.values()),'PASS',dict(counts))
