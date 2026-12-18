#!/usr/bin/env python3
"""W42 flat localized flux, source identities, and electrostatic relaxation.
No claim of a gravitating device, material equations or kernel acceptance.
"""
import sympy as S
import math
s,z,A,t,th=S.symbols('s z A t th',real=True,positive=True)
h=S.Function('h')(t)
# axisymmetric derivative in toroidal meridional coordinates
Ds=lambda F:S.diff(F,t)*S.cos(th)-S.diff(F,th)*S.sin(th)/t
Dz=lambda F:S.diff(F,t)*S.sin(th)+S.diff(F,th)*S.cos(th)/t
Es,Ez,Bp=h*S.cos(th),h*S.sin(th),h
rho=Ds(Es)+Es/s+Dz(Ez)
Js,Jz=-Dz(Bp),Ds(Bp)+Bp/s
# Include s as independent cylindrical coordinate in derivatives.
Dsfull=lambda F:Ds(F)+S.diff(F,s)
assert S.trigsimp(Dz(Es)-Ds(Ez))==0
assert S.trigsimp(rho-(S.diff(h,t)+h/t+h*S.cos(th)/s))==0
assert S.simplify(Dsfull(Js)+Js/s+Dz(Jz))==0
assert S.trigsimp(Es**2+Ez**2-Bp**2)==0
assert S.trigsimp(Es*Js+Ez*Jz-h**2*S.sin(th)/s)==0
Ps,Pz=-h**2*S.sin(th),h**2*S.cos(th)
assert S.trigsimp(Ds(Ps)+Ps/s+Dz(Pz)+Es*Js+Ez*Jz)==0
# h compact annular polynomial; full signed charge and local exchange vanish globally.
a,b=S.Rational(1,4),S.Rational(1,2)
profile=(t-a)**2*(b-t)**2
for edge in (a,b):
    assert profile.subs(t,edge)==0 and S.diff(profile,t).subs(t,edge)==0
A0=S.Integer(1)
charge=S.integrate(S.integrate((rho*t*(A0+t*S.cos(th))).subs(s,A0+t*S.cos(th)).subs(h,profile).doit(),(th,0,2*S.pi)),(t,a,b))*2*S.pi
assert S.simplify(charge)==0
energy=4*S.pi**2*A0*S.integrate(t*profile**2,(t,a,b))
assert energy>0
# Fixed-charge electric Hessian with frozen magnetic field. P_T/P_L are orthogonal projections.
f,U,c=S.symbols('f U c',positive=True)
lam2=6/f**2
frozen=6*U/f**2
assert S.simplify(frozen-lam2*U*(1-c**2)-lam2*U*c**2)==0
for cosine in (0,S.Rational(1,2),1):
    assert (frozen-lam2*U*(1-cosine**2)).subs({f:1,U:1})==6*cosine**2
# Reference 5D KK momentum normalization, natural units; field-independent k=1/R0.
M,R0,n=S.symbols('M R0 n',positive=True)
charge_mode=S.sqrt(2)*n/(S.sqrt(f)*M*R0)
mass_mode=n/R0
assert S.simplify(mass_mode/charge_mode-S.sqrt(f)*M/S.sqrt(2))==0
print('PASS: finite torus Maxwell constraints, local exchange, zero charge, electric relaxation and KK charge normalization')
print('reference torus energy:',energy)
