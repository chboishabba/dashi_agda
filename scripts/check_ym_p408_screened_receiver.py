#!/usr/bin/env python3
"""Exact C3 component projection and connected receiver norm controls.
Finite fixtures, not a Wilson integration or mass gap test.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(408)
Z=[(F(1),F(0)),(F(0),F(1)),(F(-1),F(-1))]
zero=(F(0),F(0))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1]
def scale(x,a):return x*a[0],x*a[1]
def sm(a):
    t=zero
    for b in a:t=add(t,b)
    return t
def abs2(a):return a[0]**2-a[0]*a[1]+a[1]**2
def char(u,x):return Z[sum(a*b for a,b in zip(u,x))%3]
def ft(f,u,S):return scale(F(1,len(S)),sm(mul(f[x],char(tuple(-a for a in u),x)) for x in S))
checks=0
def ck(a):
    global checks
    assert a
    checks+=1
# Component shifts with the convention ZH transforms by zeta^(-shift).
for n in (2,3,4):
    S=list(product(range(3),repeat=n)); u=[0]*n;u[0]=1;u=tuple(u)
    for d in range(n):
        target=tuple((int(i==0)+int(i==d))%3 for i in range(n))
        for _ in range(12):
            # arbitrary local real score on replica coordinates; generate ZR
            J=tuple(i for i in range(n) if rng.randrange(2))
            local=list(product(range(3),repeat=len(J)))
            raw={x:F(rng.randrange(-8,9)) for x in local}
            R={x:sm(scale(raw[tuple((x[i]+r)%3 for i in J)],Z[r]) for r in range(3)) for x in S}
            zd=(F(rng.randrange(-3,4)),F(rng.randrange(-3,4)))
            D={x:mul(zd,Z[-x[d]%3]) for x in S}
            P={x:mul(D[x],R[x]) for x in S}
            c=ft(R,target,S);z=ft(P,u,S)
            ck(z==mul(zd,c))
            if not all(i in J for i,t in enumerate(target) if t):ck(c==zero)
            # Uniform independent orbit shifts; projected receiver norm exactly |z|^2.
            Pr={x:mul(z,char(u,x)) for x in S}
            ck(sum(abs2(t) for t in Pr.values())/len(S)==abs2(z))
            ck(abs2(z)<=sum(abs2(t) for t in P.values())/len(S))
            # F of grade -1 sees precisely projected receiver.
            ck(sm(mul(Z[-x[0]%3],P[x]) for x in S)==scale(F(len(S)),z))
# Normalized score fluctuations on a finite component: spectator subtraction.
for _ in range(128):
    p=[F(rng.randrange(1,9)) for i in range(3)];p=[w/sum(p) for w in p]
    D=[F(rng.randrange(-3,4)) for i in range(3)];R=[F(rng.randrange(-4,5)) for i in range(3)]
    d=sum(a*b for a,b in zip(p,D));r=sum(a*b for a,b in zip(p,R))
    C=[(a-d)*(b-r) for a,b in zip(D,R)];c=sum(a*b for a,b in zip(p,C))
    for N in (1,3,9):
        # Independent centered spectator sum with variance N. Project it out.
        raw=sum(w*(x-c)**2 for w,x in zip(p,C))+N*sum(w*(x-d)**2 for w,x in zip(p,D))
        screened=sum(w*(x-c)**2 for w,x in zip(p,C))
        ck(raw>=screened)
        ck(raw-screened==N*sum(w*(x-d)**2 for w,x in zip(p,D)))
# A same-component score can be extensive even after exact charge projection.
for N in (1,2,9,27,81):
    # All identical cyclic grade -1 score coefficients, D grade -1.
    R={x:scale(F(N),Z[-x%3]) for x in range(3)}
    P={x:mul(Z[-x%3],R[x]) for x in range(3)}
    ck(all(P[x]==scale(F(N),Z[x]) for x in range(3)))
    ck(sum(abs2(v) for v in P.values())/3==N*N)
print(f'{checks} exact rational/cyclotomic assertions PASS')
