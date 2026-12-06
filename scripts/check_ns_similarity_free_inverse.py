#!/usr/bin/env python3
"""Exact symbolic checks of the radial conjugation and free semigroup."""
import sympy as s

r,t,nu,sigma=s.symbols('r t nu sigma', real=True)
w=s.Function('w')(r)
a=sigma+s.Rational(3,2)
f=s.exp(-a*r)*w
assert s.simplify(s.exp(a*r)*(-f-s.diff(f,r)/2+nu*s.exp(2*r)*f)-(-s.diff(w,r)/2+(nu*s.exp(2*r)+sigma/2-s.Rational(1,4))*w))==0
K=lambda t,r:s.exp(-t/4-nu*s.exp(2*r)*(s.exp(t)-1))
q=s.symbols('q',real=True)
assert s.simplify(K(t,r)*K(q,r+t/2)/K(t+q,r))==1
assert s.simplify(s.diff(K(t,r),t)-s.diff(K(t,r),r)/2+(s.Rational(1,4)+nu*s.exp(2*r))*K(t,r))==0
print('3 exact symbolic checks passed')
