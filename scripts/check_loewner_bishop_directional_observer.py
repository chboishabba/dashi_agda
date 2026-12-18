#!/usr/bin/env python3
"""Exact finite controls for comparison-free directional formula.
JMD/DASHI. Not a Bishop kernel receipt.
"""
from itertools import product

def old(x):
    v=(*x,0)
    _,j,k=sorted(range(3),key=lambda i:v[i])
    d=v[k]-v[j]
    return ((d,0),(0,d),(-d,-d))[k]

def new(x):
    a,b=x
    u,v=a+abs(a-b)-abs(b),b+abs(a-b)-abs(a)
    assert u%2==v%2==0
    return u//2,v//2

def neg(x): return tuple(-a for a in x)
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def norm(x): return max(map(abs,x))

def main():
    xs=list(product(range(-32,33),repeat=2))
    for x in xs:
        assert old(x)==new(x)
        assert sub(new(x),new(neg(x)))==x
    ys=list(product(range(-16,17),repeat=2))
    c={x:new(x) for x in ys}
    n=0
    for x in ys:
        for y in ys:
            assert norm(sub(c[x],c[y]))<=2*norm(sub(x,y))
            n+=1
    print('PASS',len(xs),'comparison-free parity and antipodal states;',n,'Lipschitz pairs')

if __name__=='__main__':
    main()
