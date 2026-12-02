#!/usr/bin/env python3
"""Exact SU2 relative plaquette curvature and linear subtraction."""
from fractions import Fraction as Q
from random import Random
from itertools import product
I=(Q(1),Q(0),Q(0),Q(0))
def mul(a,b):
    w,x,y,z=a; v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def norm2(a):return sum(x*x for x in a)
def conj(a,b):return mul(mul(a,b),inv(a))
def prod(xs):
    out=I
    for x in xs:out=mul(out,x)
    return out
def unit(v):
    r=sum(x*x for x in v);d=1+r
    return ((1-r)/d,)+tuple(2*x/d for x in v)
def d(a):return 1-a[0]
def test(ref,rel):
    signs=(1,1,-1,-1)
    P=prod([x if s==1 else inv(x) for x,s in zip(ref,signs)])
    U=[mul(a,b) for a,b in zip(rel,ref)]
    R=mul(prod([x if s==1 else inv(x) for x,s in zip(U,signs)]),inv(P))
    prefix=I; factors=[];linear=(Q(0),)*4
    for v,q,s in zip(rel,ref,signs):
        if s==-1:prefix=mul(prefix,inv(q));v=inv(v)
        factors.append(conj(prefix,v))
        linear=add(linear,conj(prefix,(Q(0),)+v[1:]))
        if s==1:prefix=mul(prefix,q)
    assert prefix==P and prod(factors)==R
    total=sum(map(d,rel))
    assert d(R)<=4*total
    error=sub(sub(R,I),linear)
    assert norm2(error)<=16*total**2
    ell=-mul(linear,P)[0]
    a=d(mul(R,P))-d(P)-ell
    assert a-d(R)==-mul(error,sub(P,I))[0]
    assert (a-d(R))**2<=32*d(P)*total**2
    return 5
if __name__=='__main__':
    rng=Random(20261202);n=0
    for _ in range(4096):
        q=[unit([Q(rng.randrange(-8,9),rng.randrange(1,12)) for _ in range(3)]) for _ in range(8)]
        n+=test(q[:4],q[4:])
    E=(I,(-I[0],*I[1:]),(Q(0),Q(1),Q(0),Q(0)))
    for r in product(E,repeat=4):
        for v in (r,tuple(reversed(r)),(I,)*4):n+=test(r,v)
    print('PASS',n,'exact relative plaquette assertions')
