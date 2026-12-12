#!/usr/bin/env python3
"""W39 exact spherical shell and EGB exterior reverse identities; not a full device."""
import sympy as S
r,R,s,b,k,q,x,a,m=S.symbols('r R s b k q x a m', positive=True)
sigma=3*(1-s)/(k*R)
p=((1-s*s)/s+2*(s-1))/(k*R)
assert S.factor(p-(1-s)**2/(k*R*s))==0
assert S.factor(sigma-p-(s-1)*(1-4*s)/(R*k*s))==0
w=(1-s)/(3*s)
u=1-s
u1=u*(-2-3*w)
u2=u*((-2-3*w)**2-(-2-3*w)+9*(1+w)*(b-w))
U=u+u1*(r-1)+u2*(r-1)**2/2
F=((1-s*s)/r**2+U**2)/(2*U)
assert S.factor(F.subs(r,1)-1)==0
assert S.factor(S.diff(F,r).subs(r,1))==0
assert S.factor(-2*S.diff(F,r,2).subs(r,1)-2*(3*b*s*s*(2*s+1)+2*s**3-s-1)/s**2)==0
# EGB Einstein branch: x=1-f, q=1+4 alpha x/r^2.
mu=r*r*x+2*a*x*x
xp=-2*x/(r*q)
qp=-2*(q-1)*(1+1/q)/r
D=lambda z:S.diff(z,r)+S.diff(z,x)*xp+S.diff(z,q)*qp
assert S.factor(D(mu).subs(a,r*r*(q-1)/(4*x)))==0
assert S.factor(mu.subs(a,r*r*(q-1)/(4*x))-r*r*x*(1+q)/2)==0
fp=2*x/(r*q)
assert S.factor(D(fp)-fp/r*(1-2/q-2/q**2))==0
assert S.factor((q*q-1)-8*a*mu/r**4).subs(q,1+4*a*x/r**2).simplify()==0
# For R/r=1/2 the branch guard q^2>15/16 implies q>sqrt(15)/4.
qmin=S.sqrt(15)/4
ratio=qmin*(1+qmin)/2
assert float(ratio)>.95
print('PASS: static shell, radial stability, EGB mass/force/tide/branch identities')
print('R/r=1/2 negative-alpha ADM ratio lower bound:',float(ratio))
