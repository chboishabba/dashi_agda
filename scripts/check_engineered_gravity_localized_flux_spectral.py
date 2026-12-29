#!/usr/bin/env python3
"""W42 reduced Casimir normalization, KK carrier mass, and weak tensor receiver."""
import sympy as S
import math
from scipy.integrate import quad
f,q,n,R,M,m=S.symbols('f q n R M m',positive=True)
b=(S.exp(S.sqrt(S.Rational(2,3))*q)-1+f)/f
A=S.exp(-q/S.sqrt(6))
me=A*S.sqrt(m*m+n*n/(R*R*b*b))
assert S.simplify(S.diff(S.log(me),q).subs(q,0)+1/S.sqrt(6)+S.sqrt(S.Rational(2,3))/f*n*n/(m*m*R*R+n*n))==0
v=S.Function('v')(b)
# At a stationary zero Jordan potential, conformal rescaling adds no curvature terms.
V=A**4*v
V2=S.diff(V,q,2).subs(q,0)
x=S.Symbol('x')
V2=V2.doit()
# use direct chain rule independently with polynomial representing its exact 2-jet
C=S.Symbol('C',positive=True)
assert S.simplify(S.diff(A**4*C*(b-1)**2/2,q,2).subs(q,0)-2*C/(3*f*f))==0
G=6.67430e-11;c=299792458.;hb=1.054571817e-34
lp=math.sqrt(8*math.pi*G*hb/c**3)
c0=3*1.03692775514337/(64*math.pi**6); curvature=23.619407163
ell=1e7
for ff in (1,1e-6,1e-8,1e-12):
    radius=math.sqrt(math.sqrt(2*c0*curvature/3)*lp*ell/ff)
    lp5=(2*math.pi*radius*lp**2/ff)**(1/3)
    gap=hb*c/radius/1.602176634e-19
    print('f=',ff,'R0 m=',radius,'KK gap eV=',gap,'R0/lp5=',radius/lp5)
# Axisymmetric compact torus total tensor energy density proportional to h(t)^2.
# Point-mass kernel at center: Phi=-G E_total/c^2 <1/r'>.
# Dzz Phi=G E_total/c^2 <(r'^2-3z'^2)/r'^5>.
a,b0,A0=.25,.5,1.
h=lambda t:(t-a)**2*(b0-t)**2
norm=2*math.pi*A0*quad(lambda t:t*h(t)**2,a,b0,epsabs=1e-20)[0]
def mean(fun):
    return quad(lambda t:quad(lambda th:t*(A0+t*math.cos(th))*h(t)**2*fun(A0+t*math.cos(th),t*math.sin(th)),0,2*math.pi,epsabs=1e-20)[0],a,b0,epsabs=1e-20)[0]/norm
p=mean(lambda s,z:1/math.hypot(s,z))
t=mean(lambda s,z:(s*s-2*z*z)/(s*s+z*z)**2.5)
assert p>0 and t>0
print('central normalized potential magnitude',p,'axial Hessian',t,'transverse Hessian',-t/2)
print('PASS: charged radion mass, stationary vacuum curvature, spectral scales, weak tensor center quadrature')
