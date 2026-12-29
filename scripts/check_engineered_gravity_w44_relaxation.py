#!/usr/bin/env python3
"""W44 abstract fixed-source variational identities; not a physical model."""
import sympy as S
Z, e, d, b = S.symbols('Z e d b', real=True)
# Equal reference electric and magnetic norm; prescribed-current Legendre term.
F = (e+d)**2/(2*Z) + Z*b*b/2 - e*b
assert S.simplify(F - (Z*(b-e/Z)**2/2 + ((e+d)**2-e**2)/(2*Z))) == 0
assert S.simplify(F.subs({d:0,b:e/Z})) == 0
# Abstract Fourier projection: two perpendicular reference directions.
x,y,z = S.symbols('x y z', real=True)
k = S.Matrix([x,y,z]); k2 = k.dot(k)
PL = k*k.T/k2; PT = S.eye(3)-PL
E = S.Matrix([1,0,0]); B = S.Matrix([0,1,0])
Q = (E.T*PL*E-B.T*PT*B)[0]
assert S.simplify(Q+z*z/k2)==0
# Exact nontrivial projection test with admissible finite-dimensional variations.
# D0 is orthogonal to the constraint space spanned by v.
Z1,Z2 = S.symbols('Z1 Z2', positive=True)
W = S.diag(1/Z1,1/Z2); D0 = S.Matrix([1,1]); v = S.Matrix([1,-1])
a = -(v.T*W*D0)[0]/(v.T*W*v)[0]
D = D0+a*v
assert S.simplify((v.T*W*D)[0])==0
reduced = ((D.T*W*D)[0]-(D0.T*W*D0)[0])/2
assert S.simplify(reduced+(a*v).dot(W*(a*v))/2)==0
assert S.factor(reduced)==-(Z1-Z2)**2/(2*Z1*Z2*(Z1+Z2))
print('PASS: magnetic square completion, exact balanced cancellation, Fourier symbol, constrained weighted projection')
