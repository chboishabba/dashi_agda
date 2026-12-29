#!/usr/bin/env python3
"""W45: abstract conserved-momentum mode; no physical-source claim."""
import sympy as S
Z,I,a,p,U,l,k,x=S.symbols('Z I a p U l k x', positive=True)
V=(p-a*x)**2/(2*I)+Z*x*x/2+U/Z
xm=a*p/(I*Z+a*a)
assert S.simplify(S.diff(V,x).subs(x,xm))==0
red=S.factor(V.subs(x,xm))
assert S.simplify(red-p*p*Z/(2*(I*Z+a*a))-U/Z)==0
ub=xm.subs(Z,1)**2/2
balanced={U:ub}
assert S.simplify(S.diff(red,Z).subs(Z,1).subs(balanced))==0
chi=a*a/(I+a*a)
assert S.simplify(S.diff(red,Z,2).subs(Z,1).subs(balanced)-2*ub*chi)==0
kin=(p-a*xm.subs(Z,1))**2/(2*I)
assert S.simplify(kin-I/a**2*ub)==0
assert S.simplify(2*ub*chi/(2*ub+kin)-2*chi**2/(1+chi))==0
# Fixed electric displacement and magnetic mode with finite source stiffness.
H=S.Matrix([[2*ub*l*l+k,l*xm.subs(Z,1)],[l*xm.subs(Z,1),1+a*a/I]])
assert S.simplify(H.det()/H[1,1]-(k+2*ub*l*l*chi))==0
# Constant inertia is an assumption: check first derivative for varying inertia.
q=S.symbols('q', real=True)
J=S.Function('J')(q); W=S.Function('W')(q)
R=p*p*W/(2*(J*W+a*a))+U/W
assert S.simplify(S.diff(R,q)-((p*p*a*a/(2*(J*W+a*a)**2)-U/W**2)*S.diff(W,q)-p*p*W**2*S.diff(J,q)/(2*(J*W+a*a)**2)))==0
# Illustrative constrained projection with an abstract penalty ratio r.
r,c=S.symbols('r c', nonnegative=True)
assert S.factor(1-(1-c)-1/(1+r))== (c*r+c-1)/(r+1)
for chi0 in [S.Rational(1,10),S.Rational(1,2),S.Rational(9,10)]:
    print('retention',chi0,'normalized stiffness per stored energy',2*chi0**2/(1+chi0))
print('PASS: Routh reduction, balanced Hessian, kinetic ledger, Schur identity, varying inertia derivative, projection penalty')
