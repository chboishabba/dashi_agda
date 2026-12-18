#!/usr/bin/env python3
"""W41: exact conditional 4D KK/Jordan-EH vertex and homogeneous support cell."""
import sympy as S
import math
q,f,U=S.symbols('q f U', real=True, positive=True)
t=S.sqrt(S.Rational(2,3)); A=S.exp(-q/S.sqrt(6))
b=(S.exp(t*q)-1+f)/f
Z=b**3
at=lambda x:S.simplify(x.subs(q,0))
assert at(S.diff(S.log(Z),q))==S.sqrt(6)/f
assert S.simplify(at(S.diff(S.log(Z),q,2))+2*(1-f)/f**2)==0
assert S.simplify(at(S.diff(Z,q,2))-(4+2*f)/f**2)==0
assert S.simplify(at(S.diff(1/Z,q,2))-(8-2*f)/f**2)==0
G=U*(Z+1/Z)/2
assert at(S.diff(G,q))==0 and at(S.diff(G,q,2))==6*U/f**2
# Reference cell: e=log principal stretches; gauge fluxes along third axis.
e=S.Matrix(S.symbols('e1:4',real=True)); v=S.Matrix([-1,-1,1]); one=S.ones(3,1)
a=-1/S.sqrt(6); W0=2*U; K=U*S.eye(3)
ej=e+a*q*one
W=W0-U*(v.dot(ej))+(ej.T*K*ej)[0]/2
# Potential value 0 and derivative chosen to cancel background support scalar charge.
# This is a local potential choice, not a derived stabilization mechanism.
V=-a*(W0+U)*q
E=G*S.exp(v.dot(e))+A*W+V*S.exp(one.dot(e))
origin={q:0,**{x:0 for x in e}}
variables=[q,*e]
assert all(S.simplify(S.diff(E,x).subs(origin))==0 for x in variables)
H=S.hessian(E,variables).subs(origin).applyfunc(S.simplify)
assert H[1:,1:]==K+U*v*v.T
rel=S.factor(H[0,0]-(H[:1,1:]*H[1:,1:].inv()*H[1:,:1])[0])
assert S.simplify(rel-U*(6/f**2-S.Rational(5,8)))==0
print('relaxed curvature / U:', S.factor(rel/U))
C=8.13616376125e42; volume=4*math.pi/3*(1-.5**3)
c=299792458.; grav=6.67430e-11
for ff in (1.,1e-3,1e-6,1e-8,1e-12):
    energy=C*volume*ff**2/6
    print('f',ff,'frozen gauge energy J',energy,'tensor compactness at 1m',2*grav*energy/c**4)
# Ideal-MHD magnetic dominance: lower bound on positive gauge scalar source.
w=S.symbols('w',nonnegative=True)
assert S.simplify((1-w)/(1+w)-(1-2*w/(1+w)))==0
# Nonrelativistic universal matter trace balance, conditional magnetic-only tangent.
for ff in (1e-6,1e-8,1e-12):
    energy=C*volume*ff**2/(4+2*ff)
    dec_support=1.5*energy/ff
    print('magnetic-only f',ff,'gauge J',energy,'DEC trace balance J',dec_support)
# Independent arithmetic audit of W40 reported regularity ratios.
for d in (1.03,2.):
    qr=math.sqrt(1-d**-4); qh=math.sqrt(1-d**-4/3)
    print('W40 r/R',d,'regular',qr*(1+qr)/2,'characteristic',qh*(1+qh)/2)
print('PASS: radion normalization, fixed-flux Hessian, stationary support cell and Schur complement')
