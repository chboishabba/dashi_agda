#!/usr/bin/env python3
"""Exact finite likelihood, Laurent Ward and quaternion Casimir controls.
These do not integrate the full continuous interacting Wilson law.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod

checks=0
def ck(b):
    global checks
    assert b
    checks+=1

# Discrete exact likelihood analogue on an interacting four-cycle. Shifts
# on sites 0,2 affect disjoint factor inventories, not disjoint neighbourhoods.
states=list(product(range(3),repeat=4))
def weight(x):
    return prod(2+((x[i]+2*x[(i+1)%4]+i)%3) for i in range(4))
def shift(x,i,t):
    y=list(x); y[i]=(y[i]+t)%3; return tuple(y)
for q in product(range(3),repeat=2):
    fibre=[x for x in states if (x[1],x[3])==q]
    Z=sum(map(weight,fibre))
    for a,b in product(range(3),repeat=2):
        # All signed likelihood differences have zero conditional mean,
        # including products of differences on disjoint action inventories.
        vals=[]
        for x in fibre:
            p=weight(x); p1=weight(shift(x,0,a));p2=weight(shift(x,2,b))
            p12=weight(shift(shift(x,0,a),2,b))
            ck(p1*p2==p*p12)
            vals.append((p,F(p1-p,p),F(p2-p,p)))
        ck(sum(p*r for p,r,s in vals)==0)
        ck(sum(p*s for p,r,s in vals)==0)
        ck(sum(p*r*s for p,r,s in vals)==0)
        for v in range(3):
            ck(sum(weight(x)*(F(weight(shift(x,0,a)),weight(x))-1) for x in fibre if x[2]==v)==0)

# Laurent polynomial Ward numerators on the actual continuous torus:
# invariant derivative represented by n (physical derivative i*n).
# Constant Fourier coefficient of derivative against an unaffected test is zero.
def mul(A,B):
    C={}
    for x,a in A.items():
        for y,b in B.items():
            z=tuple(i+j for i,j in zip(x,y));C[z]=C.get(z,0)+a*b
    return {k:v for k,v in C.items() if v}
def der(A,i,n=1):return {k:v*k[i]**n for k,v in A.items() if k[i]}
for a,b,c in product(range(1,4),repeat=3):
    P={(0,0,0):20,(1,1,0):a,(-1,-1,0):a,(0,1,1):b,(0,-1,-1):b,(1,0,-1):c,(-1,0,1):c}
    for i in range(3):
        for n in range(1,5):
            for ex in product(range(-2,3),repeat=2):
                k=list(ex);k.insert(i,0)
                ck(mul(der(P,i,n),{tuple(k):1}).get((0,0,0),0)==0)
# Quaternion identities: -sum L_a^2 = 3 I for normalized SU2 fundamental
# (unit imaginary Lie frame); insertion at a negative leg is right multiplication.
def qm(a,b):
    x,u,v,w=a;y,r,s,t=b
    return (x*y-u*r-v*s-w*t,x*r+u*y+v*t-w*s,x*s-u*t+v*y+w*r,x*t+u*s-v*r+w*y)
def conj(a):return (a[0],-a[1],-a[2],-a[3])
def neg(a):return tuple(-v for v in a)
def trace(a):return a[0]
I=(1,0,0,0); units=[(0,1,0,0),(0,0,1,0),(0,0,0,1)]
qs=[I,neg(I),*units,*map(neg,units),(F(1,2),)*4,(F(1,2),F(-1,2),F(1,2),F(-1,2))]
for a,b,c,d in product(qs,repeat=4):
    # positive link in an oriented plaquette; negative link uses inverse.
    for inverse in (False,True):
        q=conj(b) if inverse else b
        P=qm(qm(qm(a,q),c),d)
        h=0
        for e in units:
            q2=qm(q,qm(e,e)) if inverse else qm(qm(e,e),q)
            h-=trace(qm(qm(qm(a,q2),c),d))
        ck(h==3*trace(P))
        ck(h-3==-3*(1-trace(P)))
print(f'{checks} exact finite assertions PASS')
