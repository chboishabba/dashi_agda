#!/usr/bin/env python3
"""Exact symbolic/referee cuts; not a kernel or analytic existence receipt.
Theodosiadis (2024), Thms 6,7; JMD/DASHI symmetric and residual specialization.
Requires SymPy. No numerical tolerances or complex branch sampling.
"""
import sympy as s
from fractions import Fraction as Q
from itertools import product

z,u,B,a,m=s.symbols("z u B a m", nonzero=True)
alpha=-B+s.I*a
beta=B+s.I*a
k=(B+s.I*a)/(B-s.I*a)
p=-2*B/(m*(B+s.I*a))
# V=z*(alpha-beta*u)/(1-u), u=z**m.
# z*h'/h=1+p*m*k*u/(1+k*u).
assert s.cancel((alpha-beta*u)*(1+p*m*k*u/(1+k*u))-alpha*(1-u))==0
assert s.cancel(p*k+2*B/(m*(B-s.I*a)))==0

# Roots of unity sum via formal geometric series and exact cyclotomic reduction.
# sum_j (1+z/r^j)/(1-z/r^j) = m(1+z^m)/(1-z^m).
r=s.symbols("r")
root_checks=0
for n in (1,3,6,9,18):
    cyclo=s.cyclotomic_poly(n,r)
    for k0 in range(1,2*n+1):
        moment=s.rem(sum(r**((j*k0)%n) for j in range(n)),cyclo,r)
        assert moment==(n if k0%n==0 else 0)
        root_checks+=1

# Chordal transform: P/Q = z + sum_j 4 b_j/(z-k_j).
def chordal(ks,bs):
    q=s.prod(z-k0 for k0 in ks)
    pp=s.expand(z*q+sum(4*b*s.prod(z-l for i,l in enumerate(ks) if i!=j)
                         for j,b in enumerate(bs)))
    assert s.cancel(pp/q-z-sum(4*b/(z-k0) for k0,b in zip(ks,bs)))==0
    return pp
for k0,disc in ((3,-7),(4,0),(5,9)):
    assert s.discriminant(chordal([k0],[1]),z)==disc
for b,expected in ((s.Rational(1,4),z*(z*z-2)),
                   (s.Rational(1,2),z**3),(1,z*(z*z+4))):
    assert s.expand(chordal([-2,2],[b,b])-expected)==0

# Independent exact reference of the original ordered directional chart.
def coarse(x):
    a,b=x
    vals=(a,b,Q(0))
    order=sorted(range(3),key=lambda j: vals[j])
    hi,mid=order[-1],order[-2]
    d=vals[hi]-vals[mid]
    return ((d,0),(0,d),(-d,-d))[hi]
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def scale(q,x): return tuple(q*a for a in x)
def rot(x): return (-x[1],x[0]-x[1])
def neg(x): return scale(-1,x)
def norm(x): return x[0]**2-x[0]*x[1]+x[1]**2
grid=list(product((Q(i,4) for i in range(-8,9)),repeat=2))
for x in grid:
    assert sub(coarse(x),coarse(neg(x)))==x
    assert coarse(rot(x))==rot(coarse(x))
    for q in (Q(1,3),Q(1,2),Q(3,4)):
        assert coarse(scale(q,x))==scale(q,coarse(x))
        assert norm(scale(q,rot(x)))==q*q*norm(x)
    assert rot(rot(rot(x)))==x
    assert neg(rot(x))==rot(neg(x))
x=(Q(1,4),Q(1,4)); y=(Q(0),Q(0))
assert coarse(x)==coarse(y)
assert coarse(scale(Q(-1,2),x))!=coarse(scale(Q(-1,2),y))
print(f"PASS radial symbolic identity; {root_checks} cyclotomic moments; "
      f"6 chordal root fixtures; {len(grid)} directional states with 3 contractions; "
      "strict antipodal contracted collision")
