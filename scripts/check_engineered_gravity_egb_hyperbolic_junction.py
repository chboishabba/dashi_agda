#!/usr/bin/env python3
"""W40: exact exterior characteristic and generalized shell identities; no full stability claim."""
import sympy as S
import math
r,s,q,A,z,L,k=S.symbols('r s q A z L k', positive=True)
a,b=S.sqrt(1+z),S.sqrt(s*s+z)
J=3/(k*r)*(a-b)*(1+A*(1+z-(a*a+a*b+b*b)/3))
J0=S.factor(J.subs(z,0))
assert S.factor(J0-3/(k*r)*(1-s)*(1+A*(2-s-s*s)/3))==0
sub={A:(q-1)/(1-s*s)}
Jz=S.factor(S.diff(J,z).subs(z,0).subs(sub))
assert S.factor(Jz+3*(1-s)*(s+q)/(2*k*r*s*(1+s)))==0
D=lambda v:S.diff(v,r)+S.diff(v,s)*(1-s*s)/(r*q*s)+S.diff(v,A)*(-2*A/r)+S.diff(v,q)*(-2*(q-1)*(1+1/q)/r)
p=S.factor(-J0-r*D(J0)/3)
assert S.factor(p.subs({A:0,q:1})-(1-s)**2/(k*r*s))==0
# Induced brane EH: L=kappa5/kappa4, length. rho shift +3L/(k r^2), p shift -L/(k r^2).
H=J0+3*L/(k*r*r)
P=S.factor(-H-r*D(H)/3)
assert S.factor(P-p+L/(k*r*r))==0
Hz=Jz+3*L/(k*r*r)
assert S.factor(Hz.subs(L,r*(1-s)*(s+q)/(2*s*(1+s))))==0
T=r*r*q
assert S.factor(D(T)-2*r/q)==0
assert S.factor(r*D(D(T))/D(T)-(3-2/q**2))==0
assert S.factor(r*D(T)/(2*T)-1/q**2)==0
assert S.factor(r*(2*D(T)**2-T*D(D(T)))/(3*T*D(T))-(2/q**2-1))==0
# Exact shell examples, including negative coefficient A.
for ss,qq in [(S.Rational(99,100),S.Rational(17,20)),(S.Rational(9,10),S.Rational(9,10))]:
    vals={r:1,k:1,s:ss,q:qq,A:(qq-1)/(1-ss*ss),L:0}
    sig=H.subs(vals); pr=P.subs(vals)
    beta=S.factor(D(P)/D(H)).subs(vals)
    assert sig>0 and abs(pr)<sig and qq**2>S.Rational(2,3)
    print('shell',float(ss),float(qq),'p/sigma',float(pr/sig),'radial beta threshold',float(beta))
for d in [1.03,2.0]:
    q0=math.sqrt(1-d**-4); qh=math.sqrt(1-d**-4/3)
    print('r/R',d,'regular ratio',q0*(1+q0)/2,'hyperbolic ratio',qh*(1+qh)/2)
print('PASS: characteristic identities, generalized junction, induced shift and degeneracy, DEC examples')
