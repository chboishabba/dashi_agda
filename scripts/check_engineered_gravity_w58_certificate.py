#!/usr/bin/env python3
"""Exact rational certificate implications, not an enclosure of W51 data."""
from fractions import Fraction as Q
import sympy as s

# Conditional input budgets, deliberately looser than the sampled coefficients.
a0=Q(94,100); coarse=Q(40,100); complement=Q(98,100); cross=Q(6,100)
block_lower=Q(38,100); tail_loss=Q(1,100)
assert coarse>block_lower and complement>block_lower
assert (coarse-block_lower)*(complement-block_lower)>cross*cross
scalar_lower=block_lower-tail_loss
assert scalar_lower==Q(37,100)
# If the accessible mixed field has norm <= b ||y||_mu, complete the square.
b=Q(8,10); joint=Q(15,100)
assert 2*joint<=a0
assert joint*(1+2*(b/a0)**2)<=scalar_lower

# Constant-metric symbol of -div L, L=grad X + grad X^T - 2/3 div X I.
k=s.Matrix(s.symbols('k1:4', real=True)); K=(k.T*k)[0]
M=K*s.eye(3)+k*k.T/3
assert (M*k-s.Rational(4,3)*K*k).applyfunc(s.simplify)==s.zeros(3,1)
x=s.Matrix(s.symbols('x1:4', real=True))
assert s.simplify((x.T*M*x)[0]-K*(x.T*x)[0]-(k.T*x)[0]**2/3)==0
print('PASS: conditional rational scalar lower >=',scalar_lower,'and joint lower >=',joint,'; momentum principal symbol')
