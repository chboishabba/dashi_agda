#!/usr/bin/env python3
"""Independent exact polynomial checks, not execution of native proofs."""
import sympy as s
from collections import Counter
x=s.Symbol('x');checks=0
for N in range(1,13):
    M=4*N
    phi=s.Poly(s.cyclotomic_poly(M,x),x,domain=s.QQ)
    full=s.Poly.from_dict({(a*a,):1 for a in range(M)},x,domain=s.QQ)
    full=(s.Poly(1-x**N,x,domain=s.QQ)*full).rem(phi)
    c=Counter(a*a%M for a in range(2*N)); folded=s.Poly.from_dict({(a,):v for a,v in c.items()},x,domain=s.QQ)
    num=s.Poly(1-x**N,x,domain=s.QQ)*folded
    assert num.degree()<=5*N-1
    r=num.rem(phi)
    assert full==2*r
    assert (r*r).rem(phi)==s.Poly(4*N,x,domain=s.QQ)
    conj=s.Poly.from_dict({((-a)%M,):v for (a,),v in r.terms()},x,domain=s.QQ).rem(phi)
    assert conj==r
    checks+=1;print(N,flush=True)
print('PASS',checks,'orders: folded/full, degree, square, conjugation; no positive-root numerical claim')
