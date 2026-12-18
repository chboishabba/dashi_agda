#!/usr/bin/env python3
"""Exact controls for marked source and ordered-shell Taylor identities."""
import sympy as s
from itertools import product
p,k,l=s.symbols('p k l',real=True)
count=0
for a,b,c,d,e,f in product(range(-1,2),repeat=6):
    F=a+b*k+c*k*k+p*(d+e*k)+f*p*p
    G=(1+l)*F
    forward=s.expand(G).coeff(p,2).coeff(l,1)
    reverse=s.expand(G.subs({p:-p,k:k-p},simultaneous=True)).coeff(p,2).coeff(l,1)
    assert s.expand(reverse-forward-e-c)==0
    count+=1
# Rational Laurent-symbol check: derivative correction integrates to zero.
z=s.symbols('z',nonzero=True)
for a,b,c in product(range(-2,3),repeat=3):
    F0=a*z+b/z+c*z**2;F1=b*z+c/z+a/z**2
    D=lambda x:s.expand(z*s.diff(x,z))
    correction=D(F1)+D(D(F0))/2
    assert s.expand(correction).coeff(z,0)==0
    count+=1
# Actual algebra used by covariance contraction and weighted shear.
for a,b,c in product(range(-2,3),repeat=3):
    H=s.Matrix([[4+a*a,b],[b,6+b*b]])
    B=s.Matrix([[1,a],[b,c]])
    R=s.Matrix([[a,b],[c,1]])
    C=H.inv();assert s.trace(C*R)==sum((s.eye(2)[:,j].T*R*C[:,j])[0] for j in range(2))
    M=s.Matrix([[7,1],[1,9]])+B.T*C*B
    W=H.row_join(B).col_join(B.T.row_join(M));P=s.eye(2).row_join(-C*B).col_join(s.zeros(2).row_join(s.eye(2)))
    assert P.T*W*P==s.diag(H,M-B.T*C*B)
    assert P.det()==1
    q=s.trace(C*R*C*R.T);scale=1+l
    assert s.cancel(s.trace((C/scale)*(scale*R)*(C/scale)*(scale*R.T))-q)==0
    count+=4
print('PASS',count,'exact polynomial, Laurent, trace and weighted-shell controls')
