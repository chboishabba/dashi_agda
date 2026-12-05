#!/usr/bin/env python3
"""Ramified depth-nine chart, dual filtration, and finite braid transport.

Reuse #1260 original Smith coordinates a, a+b modulo 81,243.
Braid action is the classical dihedral quandle / Fox 3-colouring
representation of the textile adjacent-word alphabet, not a faithful
braid or link invariant. No physical Hamiltonian claim.
"""
from itertools import product
from random import Random
from dashi_extension_fourier_reference import fft, ifft, check_root
from dashi_oriented_spectral_receiver import rectangular

M,N=81,243
SIZE=M*N
def mul_lambda(z):
    x,y=z
    return y%M, (3*(y-x))%N

def powers():
    out=[(1,1)]
    for _ in range(9):
        out.append(mul_lambda(out[-1]))
    return out

POW=powers()
def chart(n):
    if not 0<=n<SIZE:
        raise ValueError("depth-nine digit address required")
    x=y=0
    for a,b in POW[:9]:
        digit=n%3
        n//=3
        x+=digit*a
        y+=digit*b
    return x%M,y%N

def index(xy):
    x,y=xy
    return x*N+y

def chart_table():
    table=[index(chart(n)) for n in range(SIZE)]
    if len(set(table))!=SIZE:
        raise ValueError("chart collision")
    return table

def ramified_fft(x,z,q):
    if len(x)!=SIZE:
        raise ValueError("depth-nine field required")
    check_root(z,N,q)
    smith=[0]*SIZE
    for a,b in enumerate(chart_table()):
        smith[b]=x[a]
    return rectangular(smith,M,N,pow(z,3,q),z,q)

def ramified_inverse(y,z,q):
    if len(y)!=SIZE:
        raise ValueError("depth-nine dual field required")
    check_root(z,N,q)
    smith=rectangular(y,M,N,pow(z,-3,q),pow(z,-1,q),q)
    inv=pow(SIZE,-1,q)
    return [smith[b]*inv%q for b in chart_table()]

def ideal_generators(r):
    if not 0<=r<=9:
        raise ValueError("filtration depth")
    a,b=(1,0),(0,1)
    for _ in range(r):
        a,b=mul_lambda(a),mul_lambda(b)
    return a,b

def annihilator(r):
    a,b=ideal_generators(r)
    return [((3*u*a[0]+v*a[1])%N==0 and
             (3*u*b[0]+v*b[1])%N==0)
            for u in range(M) for v in range(N)]

def conditional_average(x,r,q):
    stride=3**r
    inv=pow(SIZE//stride,-1,q)
    coarse=[sum(x[a::stride])*inv%q for a in range(stride)]
    return [coarse[a%stride] for a in range(SIZE)]

def crossing(x,i,inverse=False):
    if not 0<=i<len(x)-1:
        raise ValueError("adjacent crossing outside carrier")
    a,b=x[i:i+2]
    pair=((2*a-b)%3,a) if inverse else (b,(2*b-a)%3)
    return x[:i]+pair+x[i+2:]

def braid(x,word):
    for i,inv in word:
        x=crossing(x,i,inv)
    return x

def dual_crossing(k,i,inverse=False):
    # For pullback f(x)->f(R^-1 x), positive-exponent DFT:
    # output frequency k reads input frequency R^T k.
    a,b=k[i:i+2]
    pair=((2*a+b)%3,(-a)%3) if inverse else ((-b)%3,(a+2*b)%3)
    return k[:i]+pair+k[i+2:]

def run():
    q=487
    z=next(a for a in range(2,q) if pow(a,N,q)==1 and pow(a,N//3,q)!=1)
    assert POW[9]==(0,0)
    assert len(chart_table())==SIZE
    masks=[annihilator(r) for r in range(10)]
    assert [sum(m) for m in masks]==[3**r for r in range(10)]
    rng=Random(369)
    x=[rng.randrange(q) for _ in range(SIZE)]
    y=ramified_fft(x,z,q)
    assert ramified_inverse(y,z,q)==x
    for r,mask in enumerate(masks):
        assert ramified_fft(conditional_average(x,r,q),z,q)==[a if keep else 0 for a,keep in zip(y,mask)]
    states=list(product(range(3),repeat=3))
    left=[(0,False),(1,False),(0,False)]
    right=[(1,False),(0,False),(1,False)]
    comm=[(0,False)]*2+[(1,False)]*2+[(0,True)]*2+[(1,True)]*2
    assert sum(braid(x,comm)!=x for x in states)==24
    for x in states:
        assert braid(x,left)==braid(x,right)
        for i in (0,1):
            assert crossing(crossing(x,i),i,True)==x
            for k in states:
                for inv in (False,True):
                    assert sum(a*b for a,b in zip(crossing(x,i,inv),k))%3==sum(a*b for a,b in zip(x,dual_crossing(k,i,inv)))%3
    print("PASS ramified full roundtrip, ten conductor masks, braid inverses, YB and dual action")
if __name__=="__main__":
    run()
