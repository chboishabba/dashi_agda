#!/usr/bin/env python3
"""Exact rational Taylor coefficients of native dyadic Schur Wilson action.

Independent algebraic certification: reuse integer native plaquette rows from
check_ym_native_bloch_quantum_certificate_20261202.py. No floating point in
the coefficient or factorization. Tests along p=(t,0,0,0), physical axis 2
transverse; original selected-edge axis order is preserved.
Not the order-one quantum polarization coefficient.
"""
from collections import defaultdict
from math import comb,factorial
from itertools import product
import sympy as sp
from check_ym_native_bloch_quantum_certificate_20261202 import (
    RF,RS,HCOEF,BCOEF,CCOEF,SELECTED)

def derivative_symbol(symbol,n,m,axis,order):
    a=sp.zeros(n,m)
    for (i,j,shift),value in symbol.items():
        a[i,j]+=value*shift[axis]**order
    return a

def main():
    max_order=4
    h=[derivative_symbol(HCOEF,45,45,0,k) for k in range(max_order+1)]
    b=[derivative_symbol(BCOEF,45,4,0,k) for k in range(max_order+1)]
    c=[derivative_symbol(CCOEF,4,4,0,k) for k in range(max_order+1)]
    transverse=[i for i,(offset,axis) in enumerate(SELECTED) if axis==2][0]
    u=sp.eye(4)[:,transverse]
    b=[matrix*u for matrix in b]
    # H(0) is invertible in the actual root-tree/free-holonomy gauge.
    solver=h[0].inv()
    x=[]
    coefficients=[]
    for n in range(max_order+1):
        target=b[n]
        for k in range(1,n+1):
            target-=comb(n,k)*h[k]*x[n-k]
        x.append(solver*target)
        value=(u.T*c[n]*u)[0]
        for k in range(n+1):
            value-=comb(n,k)*(-1)**k*(b[k].T*x[n-k])[0]
        coefficient=sp.I**n*value/factorial(n)
        assert coefficient.is_rational
        coefficients.append(coefficient)
    assert coefficients==[0,0,1,0,-sp.Rational(31,96)],coefficients
    # Coarse Wilson curl at this momentum has 4 sin^2(p/2),
    # so Q_c-Q_eff has leading positive derivative coefficient 23/96.
    assert sp.Rational(-1,12)-coefficients[4]==sp.Rational(23,96)
    print("PASS exact rational native Schur coefficients",coefficients)
    print("PASS leading Wilson irrelevant residual = +23/96 p^4")
if __name__=="__main__":main()
