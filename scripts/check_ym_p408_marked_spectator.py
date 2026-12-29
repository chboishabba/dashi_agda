#!/usr/bin/env python3
"""Exact controls for P.408 replica spectator trace and directed return.
Finite diagonal transfer fixtures in their eigenbasis; not Wilson integration.
"""
from fractions import Fraction as Q
from itertools import product

checks = 0

def ck(condition):
    global checks
    assert condition
    checks += 1

# Include equal positive eigenvalues, null eigenvalues, nonsymmetric marks.
for lam in ((Q(1),Q(1,2),Q(1,3)),(Q(1),Q(1),Q(1,4)),(Q(1),Q(2,3),Q(0))):
    n = len(lam)
    pairs = list(product(range(n),repeat=2))
    for seed in range(5):
        H = [[Q(((3*i+7*j+seed+2*i*j)%11)-5,3) for j in range(n)] for i in range(n)]
        for f in (1,2):
            for M in (5,8,11):
                Z = sum(x**(M+2*f) for x in lam)
                def one(r):
                    out = {}
                    for i,j in pairs:
                        if lam[i]==0 or lam[j]==0 or lam[i]==lam[j]:
                            continue
                        x = lam[j]/lam[i]
                        out[x] = out.get(x,0)+H[i][j]**2*lam[i]**(M-r)*lam[j]**r/Z
                    return out
                def two(r):
                    out = {}
                    static = Q(0)
                    for (i,k),(j,l) in product(pairs,repeat=2):
                        a,b=lam[i]*lam[k],lam[j]*lam[l]
                        if not a or not b:
                            continue
                        D=H[i][j]*lam[k]**f*(k==l)-lam[i]**f*(i==j)*H[k][l]
                        val=D**2*a**(M-r)*b**r/(2*Z**2)
                        if a==b:
                            static += val
                        else:
                            x=b/a
                            out[x]=out.get(x,0)+val
                    return {x:v for x,v in out.items() if v},static
                for r in range(1,M-1):
                    a,static=two(r)
                    ck(a=={x:v for x,v in one(r).items() if v})
                    C=static+sum(a.values())
                    raw=sum(H[i][j]**2*lam[i]**(M-r)*lam[j]**r for i,j in pairs)/Z
                    mean=sum(H[i][i]*lam[i]**(M+f) for i in range(n))/Z
                    ck(C==raw-mean**2)
                    for s in range(1,M-r):
                        b,static2=two(r+s)
                        ck(static==static2)
                        F=sum(v*(1-x**s) for x,v in a.items() if x<1)
                        R=sum(v*(x**s-1) for x,v in a.items() if x>1)
                        ck(F>=0 and R>=0)
                        ck(sum(a.values())-sum(b.values())==F-R)
                        for Rref in range(r+s,M):
                            c,static3=two(Rref)
                            ck(R<=Q(s,Rref-r)*(sum(c.values())+static3))
print(f'{checks} exact assertions PASS')
