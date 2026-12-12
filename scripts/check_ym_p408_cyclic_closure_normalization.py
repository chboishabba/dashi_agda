#!/usr/bin/env python3
"""Exact finite C3 orbit closure normalization; no Wilson gap claim."""
from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(408)
checks=0

def ck(x):
    global checks
    assert x
    checks+=1

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def tr(a):return sum(a[i][i] for i in range(len(a)))
def conv(a,b):return [sum(a[j]*b[(k-j)%3] for j in range(3)) for k in range(3)]
def ft(a):return (a[0]-a[2],a[1]-a[2])
def norm2(x):return x[0]**2-x[0]*x[1]+x[1]**2
states=list(product(range(2),repeat=3))
orbits=[]
for x in states:
    if x==min(x[g:]+x[:g] for g in range(3)):orbits.append(x)

def powm(a,n):
    t=[[F(int(i==j)) for j in range(2)] for i in range(2)]
    for _ in range(n):t=mm(t,a)
    return t
for r in (F(1,4),F(1,2),F(3,4),F(9,10)):
    P=[[(1+r)/2,(1-r)/2],[(1-r)/2,(1+r)/2]]
    for widths in ((1,1),(1,2),(2,3),(1,1,1),(1,2,3),(2,1,1,2)):
        L=sum(widths);K=[powm(P,w) for w in widths];Z=tr(powm(P,L));Z3=tr(powm(P,3*L)); totals=[F(0)]*3
        marknum=(F(0),F(0)); absbudget=F(0);weightedD=F(0)
        # Orbit representative sum: each node orbit has multiplicity |orbit|.
        # Global frame averaging is uniform including nonfree orbits.
        for os in product(orbits,repeat=len(K)):
            rows=[]; weight=F(3)
            for x,y,k in zip(os,os[1:]+os[:1],K):
                row=[]
                for g in range(3):
                    v=F(1)
                    for j in range(3):v*=k[x[j]][y[(j+g)%3]]
                    row.append(v)
                s=sum(row);rows.append([v/s for v in row]);weight*=s*len(set(x[g:]+x[:g] for g in range(3)))/3
            a=rows[0];b=[F(1),F(0),F(0)]
            for row in rows[1:]:b=conv(b,row)
            c=conv(a,b);D=c[0];weightedD+=weight*D
            for g in range(3):totals[g]+=weight*c[g]
            n=ft([a[g]*b[-g%3] for g in range(3)])
            al2,be2=norm2(ft(a)),norm2(ft(b))
            # An exact squared version of the triangle bound with rational caps.
            al=next(F(i,100) for i in range(101) if F(i,100)**2>=al2)
            be=next(F(i,100) for i in range(101) if F(i,100)**2>=be2)
            ck(9*norm2(n)<=(al+be+al*be)**2)
        ck(totals==[Z**3,Z3,Z3]);ck(weightedD==Z**3)
        ck(F(1,3)<=weightedD/sum(totals)<=1)
        ck(1<=sum(totals)/weightedD<=3)
print(checks,'exact assertions PASS')
