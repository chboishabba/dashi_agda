#!/usr/bin/env python3
"""Exact quaternion local drift remainder; not an interacting limit test."""
from fractions import Fraction as Q
from itertools import product
from random import Random
I=(Q(1),Q(0),Q(0),Q(0))
E=[tuple(Q(i==c+1) for i in range(4)) for c in range(3)]
SIGNS=(1,1,-1,-1)
def mul(a,b):
    w,x,y,z=a; v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,
            w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
def conj(a): return (a[0],)+tuple(-x for x in a[1:])
def neg(a): return tuple(-x for x in a)
def prod(xs):
    out=I
    for x in xs:out=mul(out,x)
    return out
def unit(v):
    r=sum(x*x for x in v); d=1+r
    return ((1-r)/d,)+tuple(2*x/d for x in v)
def test(q):
    ds=[1-x[0] for x in q]
    p=[x if s==1 else conj(x) for x,s in zip(q,SIGNS)]
    assert all(sum(z*z for z in x)==1 for x in q)
    assert 1-prod(p)[0]<=4*sum(ds)
    count=2
    for l,c in product(range(4),range(3)):
        factors=p.copy()
        factors[l]=mul(E[c],p[l]) if SIGNS[l]==1 else neg(mul(p[l],E[c]))
        drift=-prod(factors)[0]
        linear=SIGNS[l]*sum(s*x[c+1] for s,x in zip(SIGNS,q))
        assert abs(drift-linear)<=32*sum(ds)
        count+=1
    return count
if __name__=='__main__':
    rng=Random(20261202); n=0
    for _ in range(256):
        q=[unit([Q(rng.randint(-9,9),rng.randint(1,13)) for _ in range(3)]) for j in range(4)]
        n+=test(q)
    for q in product((I,neg(I),*E),repeat=4): n+=test(q)
    assert 48*8*2304**(3//2)==884736 # integer sanity only
    assert 48*8*2304*48==42467328
    # e^18 exceeds 42467328 by a positive partial sum of its exact series.
    from math import factorial
    assert sum(Q(18**k,factorial(k)) for k in range(41))>42467328
    print(f'PASS {n} exact quaternion checks, plus explicit pressure-ratio constant')
