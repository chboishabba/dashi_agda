#!/usr/bin/env python3
"""Exact W38 algebra; no full perturbation, external receiver or kernel acceptance."""
import sympy as s
r,R,k,b,x,y=s.symbols('r R k b x y', positive=True)
rho0=6/(k*R)
rho=lambda b: rho0*(1+(b-1)/2-3*(b-1)**2/16)
p=-rho(b)+2*b*s.diff(rho(b),b)/3
cs=s.simplify(s.diff(p,b).subs(b,1)/s.diff(rho(b),b).subs(b,1))
V=1-(k*r*rho(R**2/r**2)/6)**2
assert s.simplify(V.subs(r,R))==0 and s.simplify(s.diff(V,r).subs(r,R))==0
assert cs==-s.Rational(5,6) and s.simplify(s.diff(V,r,2).subs(r,R))==1/R**2
texture=1-(k*r*(3/(k*R)+3*R/(k*r**2))/6)**2
assert s.simplify(s.diff(texture,r,2).subs(r,R))==-2/R**2
I=s.eye(3)
def energy(F):
    B=F.T*F
    b=s.trace(B)/3
    return s.expand(1+(b-1)/2-3*(b-1)**2/16-s.trace((B-b*I)**2)/48)
F=I.copy();F[0,1]=x
G=I.copy();G[0,0]=1+x
assert energy(F).coeff(x,2)==s.Rational(1,8)
assert energy(G).coeff(x,2)==s.Rational(1,36)
a=s.symbols('a',real=True)
assert s.integrate(-s.cos(a)*s.sin(a),(a,s.pi/2,s.pi))==s.Rational(1,2)
print("PASS: round junction radial potential, texture instability, elastic local longitudinal/transverse stiffness, torus negative-null integral")
print("Conditional radial frequency squared:", 1/(2*R**2))
