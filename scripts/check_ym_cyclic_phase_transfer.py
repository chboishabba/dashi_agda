#!/usr/bin/env python3
"""Exact C3 transfer/phase-history comparators, not a physical Wilson gap."""
from fractions import Fraction as Q
from itertools import product


def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1])
def scale(c,a):return (c*a[0],c*a[1])
def conj(a):return (a[0]-a[1],-a[1])
def total(xs):
    s=(Q(0),Q(0))
    for x in xs:s=add(s,x)
    return s


def run():
    checks=0; W=[(1,0),(0,1),(-1,-1)]
    v=(1,-1,0);u=(1,1,-2)
    P=[[Q(1,3)+Q(v[i]*v[j],4)+Q(u[i]*u[j],24) for j in range(3)] for i in range(3)]
    P2=[[sum(P[i][l]*P[l][j] for l in range(3)) for j in range(3)] for i in range(3)]
    X=list(product(range(3),repeat=3)); rot=lambda x,l:x[l:]+x[:l]
    reps=sorted({min(rot(x,l) for l in range(3)) for x in X})
    nu={s:Q(len({rot(s,l) for l in range(3)}),27) for s in reps}
    def K(P,s,t,l):
        a=Q(27)
        for j in range(3):a*=P[s[j]][t[(j+l)%3]]
        return a
    def D(P,s,t):return scale(Q(1,3),total(scale(K(P,s,t,l),W[l]) for l in range(3)))
    def E(P,s,t):return sum(K(P,s,t,l) for l in range(3))/3
    for s in reps:
        assert sum(nu[t]*E(P,s,t) for t in reps)==1;checks+=1
        for t in reps:
            assert D(P,s,t)==conj(D(P,t,s));checks+=1
            assert D(P2,s,t)==total(scale(nu[z],mul(D(P,s,z),D(P,z,t))) for z in reps);checks+=1
        f=lambda x:total(scale(v[x[j]],W[-j%3]) for j in range(3))
        assert total(scale(nu[t],mul(D(P,s,t),f(t))) for t in reps)==scale(Q(1,2),f(s));checks+=1
    for a,b,c in product(range(1,7),repeat=3):
        p=[Q(x,a+b+c) for x in (a,b,c)]
        z=total(scale(p[l],W[l]) for l in range(3));n2=mul(z,conj(z))
        assert n2==(Q(3,2)*sum(x*x for x in p)-Q(1,2),0);checks+=1
        assert n2[0]<=(1-3*min(p))**2;checks+=1
        # Conditional path increment convolution equals character multiplication.
        pp=[sum(p[l]*p[(k-l)%3] for l in range(3)) for k in range(3)]
        assert total(scale(pp[l],W[l]) for l in range(3))==mul(z,z);checks+=1
    print(f'{checks} exact assertions PASS')


if __name__=='__main__':run()
