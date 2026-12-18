#!/usr/bin/env python3
"""Exact noncommuting SU2 plaquette Walsh and transverse charge controls."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

def mul(a,b):
    x,y,z,w=a;u,v,s,t=b
    return (x*u-y*v-z*s-w*t,x*v+y*u+z*t-w*s,x*s-y*t+z*u+w*v,x*t+y*s-z*v+w*u)
def adj(a):return (a[0],-a[1],-a[2],-a[3])
def unit(v):
    d=1+sum(x*x for x in v)
    return ((1-sum(x*x for x in v))/d,*(2*x/d for x in v))
def d2(a,b):return sum((x-y)**2 for x,y in zip(a,b))
def plaquette(v):return mul(mul(v[0],v[1]),mul(adj(v[2]),adj(v[3])))
def check(pairs):
    ds=[d2(*p) for p in pairs]
    vals={s:plaquette([p[i] for p,i in zip(pairs,s)])[0]+plaquette([p[1-i] for p,i in zip(pairs,s)])[0] for s in product((0,1),repeat=4)}
    count=0
    for i,j in combinations(range(4),2):
        J=sum(v*(-1)**(s[i]+s[j]) for s,v in vals.items())/16
        assert 4*J*J<=ds[i]*ds[j];count+=1
    # Sufficient rational visibility test: sum of three distances <= 1/2 d_i
    # follows from 3 sum of squares <= d_i^2/4.
    for i in range(4):
        if 12*sum(d for j,d in enumerate(ds) if i!=j)<=ds[i]:
            for s in product((0,1),repeat=4):
                a=plaquette([p[j] for p,j in zip(pairs,s)])
                b=plaquette([p[1-j] for p,j in zip(pairs,s)])
                assert 4*d2(a,b)>=ds[i];count+=1
                assert 32*max(1-a[0],1-b[0])>=ds[i];count+=1
    return count

def main():
    rng=Random(369);count=0
    def q():return unit([F(rng.randrange(-4,5),7) for _ in range(3)])
    for _ in range(80):
        count+=check([(q(),q()) for _ in range(4)])
        for i in range(4):
            pairs=[(q(),q()) if j==i else (lambda a:(a,a))(q()) for j in range(4)]
            count+=check(pairs)
    for m in range(1,11):
        # Every large edge assigned to at least one endpoint; no site covers >2.
        for mask in range(1<<m):
            edges=[i for i in range(m) if mask>>i&1]
            if 2*len(edges)<m:continue
            for assignment in product((0,1),repeat=len(edges)):
                sites={i+b for i,b in zip(edges,assignment)}
                assert 4*len(sites)>=m;count+=1
    print(count,'exact noncommuting and charge-count controls PASS')
if __name__=='__main__':main()
