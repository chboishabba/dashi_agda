#!/usr/bin/env python3
"""Exact rational linear-vs-nonlinear controls, not a real analytic proof.
JMD/DASHI; original directional chart and Theodosiadis radial Taylor jet.
"""
from fractions import Fraction as Q
from itertools import product

def coarse(x):
    v=(*x,0)
    _,j,k=sorted(range(3),key=lambda j:v[j])
    d=v[k]-v[j]
    return ((d,0),(0,d),(-d,-d))[k]

def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c-b*d

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def scale(r,x):
    return tuple(r*a for a in x)

def power(x,n):
    y=(1,0)
    for _ in range(n):
        y=mul(y,x)
    return y

def main():
    cases=0
    for k in range(3):
        u=scale(Q(1,2),power((0,1),k))
        for x in product(range(-16,17),repeat=2):
            assert coarse(mul(u,x))==mul(u,coarse(x))
            cases+=1
    # Exact fourth-order jet of symmetric m=3 stationary radial flow,
    # a=0,B=1, lambda=1/2, c=-2/3. This is a polynomial truncation,
    # not a certified evaluation of the complete Loewner map.
    def jet(x):
        return add(scale(Q(1,2),x),scale(Q(-7,24),power(x,4)))
    x=(Q(1,4),Q(0))
    y=(Q(1,4),Q(-1,8))
    assert coarse(x)==coarse(y)==(Q(1,4),0)
    assert coarse(jet(x))==(Q(761,6144),0)
    assert coarse(jet(y))==(Q(775,6144),0)
    print(f"PASS {cases} C3 linear contraction controls; exact nonlinear jet collision")

if __name__=="__main__":
    main()
