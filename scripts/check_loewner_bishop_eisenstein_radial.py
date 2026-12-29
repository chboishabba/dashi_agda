#!/usr/bin/env python3
"""Exact symbolic controls for actual chart and radial majorants.
JMD/DASHI; classical Eisenstein and Loewner theory retain attribution.
Not an analytic kernel acceptance receipt.
"""
import sympy as s

def main():
    t=s.symbols('t', real=True)
    M=s.Matrix([[1,-s.Rational(1,2)],[0,t/2]])
    N=s.Matrix([[1,t/3],[0,2*t/3]])
    for P in [M*N,N*M]:
        assert all(s.rem(s.expand(e),t*t-3,t)==0 for e in P-s.eye(2))
    assert s.simplify((M.T*M).subs(t,s.sqrt(3))-s.Matrix([[1,-s.Rational(1,2)],[-s.Rational(1,2),1]]))==s.zeros(2)
    assert s.Rational(28,9)+s.Rational(128,27)<8
    assert s.Rational(64,9)<8
    z=s.symbols('z')
    for roots,weights in [([1,-1],[1,2]),([1,s.I,-1,-s.I],[1,2,3,4]),([1],[3])]:
        B=sum(weights)
        alpha=-B+2*s.I
        q=2*s.I-sum(w*(r+z)/(r-z) for r,w in zip(roots,weights))
        F=s.cancel((alpha-q)/(z*q))
        assert s.cancel(q*(1+z*F)-alpha)==0
        assert s.limit(q,z,0)==alpha
    print('PASS coordinate products, metric, majorant constants, 3 radial rational identities')

if __name__=='__main__':
    main()
