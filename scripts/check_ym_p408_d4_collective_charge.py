#!/usr/bin/env python3
"""Exact selected D4 weak-chart charge/fibre calculation, not Wilson mass gap.
Original CF4-CF8, F27 and P.93 signed gluing remain authoritative.
"""
from fractions import Fraction as F
from itertools import product
import sympy as S

def char(k):
    return F(1) if k%3==0 else F(-1,2)

def coord(a,b,c):
    g3=2*(c+a-b)%3
    return (0,a,g3,(g3+b)%3)

def weight(g,r,s):
    return r**(int(g[0]==g[1])+int(g[2]==g[3]))*s**sum(
        g[i]==g[j] for i in (0,1) for j in (2,3))

def certify():
    r,s,x=S.symbols('r s x',positive=True)
    gs=[(0,)+a for a in product(range(3),repeat=3)]
    qs=[q for q in product(range(3),repeat=4) if sum(q)%3==0]
    Z=S.expand(sum(weight(g,r,s) for g in gs))
    classes={}
    for q in qs:
        n=S.expand(sum(weight(g,r,s)*char(sum(a*b for a,b in zip(q,g))) for g in gs))
        classes.setdefault(n,[]).append(q)
    limits=sorted((len(qs),str(S.limit((n/Z).subs({r:x**6,s:x**7}),x,0)))
                  for n,qs in classes.items())
    assert limits==[(1,'1'),(2,'1'),(4,'-1/2'),(4,'1/4'),(8,'-1/2'),(8,'1/4')]
    checks=0
    for den in range(1,13):
        for num in range(1,den+1):
            x=F(num,den);r=x**6;s=x**7
            Zs=[]
            for c in range(3):
                A,B,C=(r*r*s**4,r,s*s) if c==0 else (r*r,r*s*s,s)
                table={(a,b):weight(coord(a,b,c),r,s)
                       for a,b in product(range(3),repeat=2)}
                for (a,b),v in table.items():
                    expected=A if a==b==0 else B if a*b==0 else C
                    assert v==expected;checks+=1
                Z=sum(table.values());Zs.append(Z)
                for i,j in product(range(3),repeat=2):
                    if i==j==0:continue
                    coeff=sum(v*char(i*a+j*b) for (a,b),v in table.items())/Z
                    assert abs(coeff)<=F(1,2);checks+=1
                for (a,b),v in table.items():
                    if c==0:
                        pred=A+(C-A)*int((a,b)!=(0,0))+(B-C)*int((a==0)!=(b==0))
                    else:
                        pred=B+(A-B)*int((a==0)==(b==0))+(C-A)*int(a!=0 and b!=0)
                    assert v==pred;checks+=1
            assert Zs[1]==Zs[2];checks+=1
            Z=sum(Zs);Bstar=(Zs[0]-Zs[1])/Z
            assert 1-Bstar==3*(r*r+4*r*s*s+4*s)/Z;checks+=1
            for i,j,k in product(range(3),repeat=3):
                if i==j==0:continue
                val=sum(weight(coord(a,b,c),r,s)*char(i*a+j*b+k*c)
                        for a,b,c in product(range(3),repeat=3))/Z
                assert abs(val)<=F(1,2);checks+=1
    assert checks==8112
    return dict(fourier_classes=limits,finite_checks=checks,
                conditional_bound='1/2',physical_gap_claimed=False)

if __name__=='__main__':
    print(certify())
