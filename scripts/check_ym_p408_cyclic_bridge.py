#!/usr/bin/env python3
"""Exact C3 periodic bridge, future-consumer collision, and product spectator controls."""
from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(408)
checks=0

def ck(x):
    global checks
    assert x
    checks+=1

# a+b*zeta, zeta^2=-1-zeta
Z=[(F(1),F(0)),(F(0),F(1)),(F(-1),F(-1))]
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y):
    a,b=x;c,d=y
    return (a*c-b*d,a*d+b*c-b*d)
def scale(t,x):return (t*x[0],t*x[1])
def norm2(x):return x[0]**2-x[0]*x[1]+x[1]**2
def sm(xs):
    out=(F(0),F(0))
    for x in xs:out=add(out,x)
    return out
def ft(a,k):return sm(scale(v,Z[(k*j)%3]) for j,v in enumerate(a))
def conv(a,b):return [sum(a[j]*b[(k-j)%3] for j in range(3)) for k in range(3)]
def arc(rows):
    a=[F(1),F(0),F(0)]
    for b in rows:a=conv(a,b)
    return a
def prob(xs):return [F(x,sum(xs)) for x in xs]
for m,n in product(range(1,4),repeat=2):
    for trial in range(20):
        rows=[prob([rng.randrange(1,15) for _ in range(3)]) for _ in range(m+n)]
        a,b=arc(rows[:m]),arc(rows[m:])
        den=sum(a[g]*b[-g%3] for g in range(3))
        brute=[F(0)]*3
        for gs in product(range(3),repeat=m+n):
            if sum(gs)%3:continue
            w=F(1)
            for row,g in zip(rows,gs):w*=row[g]
            brute[sum(gs[:m])%3]+=w
        ck(brute==[a[g]*b[-g%3] for g in range(3)])
        ck(sum(brute)==den)
        for q in range(3):
            direct=ft(brute,q)
            fourier=scale(F(1,3),sm(mul(ft(a,(s+q)%3),ft(b,s)) for s in range(3)))
            ck(direct==fourier)
        for k in (1,2):
            aa=(F(1),F(0));bb=aa
            for row in rows[:m]:aa=mul(aa,ft(row,k))
            for row in rows[m:]:bb=mul(bb,ft(row,k))
            ck(aa==ft(a,k));ck(bb==ft(b,k))
        # Rational upper caps from norm^2 <= max(|a|,|b|)^2 *3, or exact rational ceiling grid.
        def cap(x):
            return next(F(k,100) for k in range(101) if F(k,100)**2>=norm2(x))
        al,be=cap(ft(a,1)),cap(ft(b,1))
        if 2*al*be<1:
            bound=min(F(1),(al+be+al*be)/(1-2*al*be))
            ck(norm2(scale(1/den,ft(brute,1)))<=bound**2)
        ck(norm2(ft(a,1))==1-3*(a[0]*a[1]+a[1]*a[2]+a[2]*a[0]))
# Same individual uniform marginals, distinct admissible joint consumer.
u=F(1,3)
J=[[u if (i+j)%3==0 else F(0) for j in range(3)] for i in range(3)]
I=[[u*u]*3 for i in range(3)]
ck([sum(x) for x in J]==[sum(x) for x in I])
ck([sum(row[j] for row in J) for j in range(3)]==[sum(row[j] for row in I) for j in range(3)])
ck(sm(scale(J[i][j],Z[(i+j)%3]) for i,j in product(range(3),repeat=2))==(F(1),F(0)))
ck(sm(scale(I[i][j],Z[(i+j)%3]) for i,j in product(range(3),repeat=2))==(F(0),F(0)))
# Full-boundary cyclic alignment in a gapped product transfer, at one orbit fixture.
for r in (F(1,4),F(1,2),F(3,4)):
    a,b=(1+r)/2,(1-r)/2
    for N in (1,2,4,8,16):
        p=prob([a**(3*N),(a*b*b)**N,(a*b*b)**N])
        ck(ft(p,1)==((a**(3*N)-(a*b*b)**N)/(a**(3*N)+2*(a*b*b)**N),F(0)))
        ck(ft(p,1)[0]>0)
print(f'{checks} exact rational/cyclotomic assertions PASS')
