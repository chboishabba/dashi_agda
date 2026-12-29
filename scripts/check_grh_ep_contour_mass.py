#!/usr/bin/env python3
"""EP 22--25 scalar comparisons from actual reflected mass and BMOR 1.1.
Conditional on actual completed log derivative identity and count theorem.
"""
from mpmath import iv
import sympy as S
iv.dps=40
V=iv.mpf; pi=iv.pi
# Re digamma bound log|z| + 1/(2 |Im z|), see ordinary proof.
assert (2-iv.ln(2*pi)+V(9)/242+V(1)/9).b<V('.5')
# BMOR full band: both endpoints in high-ell branch at T>=10,q>=3.
assert iv.ln(33/(2*pi)).a>V('1.567')
assert (iv.exp(1)*V('1.3')/(2*pi)).b<1
assert (2*(1/pi+V('.22737'))).b<V('1.092')
constant=10/pi*iv.ln(V(11)/9)+V('.22737')*iv.ln(V('1.43'))-(2/pi+V('.45474'))*iv.ln(2*pi)-2/pi-1
assert constant.b<V('-1.250')
# Near: with L=log(q(T+1)), J=13/12*(L+.5), clearance >=1/(J+1).
# A=1.092 L+4log L-1.25 > J, since L>0 and log L>1.
assert iv.ln(iv.ln(V(33))).a>1
L,W=S.symbols('L W', nonnegative=True);Q=S.Rational
J=Q(13,12)*(L+Q(1,2)); A=Q('1.092')*L+4*(1+W)-Q('1.250')
for p in [A-J, A+1-(J+1)]:
    assert all(c>=0 for c in S.Poly(p,L,W).coeffs())
near=Q('2.385')*L**2+Q('17.472')*L*(1+W)-Q('3.276')*L+32*(1+W)**2-12*(1+W)+Q('.625')
assert S.expand(near-2*A*(A+1))==Q('.000072')*L**2
# Far spectral mass (13/4)*(L+.5), right line cap 1,
# and extra 3/(T-1)^2 in gamma estimate fit original outer constant.
# EP outer = (13/8)log((T+1)^2/4+9/4)+10.868 Q+78.232;
# lower >= 3.25 log(T+1) - (13/8)log4 + 10.868 Q+78.232.
assert (V('78.232')-V(13)/8*iv.ln(4)-V(13)/8-1-V(3)/81).a>0
assert V('10.868')>V('3.25')
# The old Lemma25 combines the near constant .625 and outer 78.232
# with .570. We used 1 instead but are already charging extra into
# outer slack; the original .570 is not needed for Lemma25.
print('PASS mass cap, band count constants, near polynomial, outer+Gamma budget')
print('band additive constant',constant)
