#!/usr/bin/env python3
"""Exact scalar EP consumer certificates. Analytic inputs remain explicit.
DASHI/Johl Brown; EP arXiv:2003.01925v4 Theorem 3 and §4.
"""
from fractions import Fraction as F
import sympy as s
Q=s.symbols('Q', nonnegative=True)
r=s.Rational
# Bounds on log 2 via the positive atanh series and its geometric tail.
z=F(1,3); n=12
lo=2*sum((z**(2*j+1)/F(2*j+1) for j in range(n)),F(0))
hi=lo+2*z**(2*n+1)/(F(2*n+1)*(1-z*z))
assert lo>F(693147,10**6) and hi<F(693148,10**6)
assert 1/lo<F(145,100)
assert 2*lo>1
# e bounds via positive Taylor series.
e0=sum((F(1,s.factorial(j)) for j in range(12)),F(0))
e1=e0+F(1,s.factorial(12))*F(13,12)
assert e0>F(27,10) and e0/4>F(67,100) and e0**2/64>F(113,1000)
assert 2*sum((z**(2*j+1)/F(2*j+1) for j in range(n)),F(0))<F(7,10)
# log L <= L/4+log4-1 <= L/4+2/5. Thus L log L exp(-L/4)
# <=16/e^2+8/(5e)<3; valid for all L>0.
assert 16/e0**2+F(8,5)/e0<3
# -log(log 2) <= (1-log 2)/log 2 < .45 by log u<=u-1.
assert (1-lo)/lo<F(45,100)
# pi lower bound using Machin's identity.
def atan(t):
    p=sum(((-1)**j*t**(2*j+1)/F(2*j+1) for j in range(10)),F(0))
    return p,p+t**21/21
al,ah=atan(F(1,5));bl,bh=atan(F(1,239));pi0=16*al-4*bh
assert pi0>F(314159,100000)
assert F(11,24)/pi0 < F(146,1000)
# R1 replacement: original preceding odd-average term with bound 2 log q+8.
R= r('4.179')*Q+r('108.563')
B=r('.184')*Q+r('8.250')
C=r('5.314')*Q+r('124.318')+r('1.4262')
D=r('5.048')*Q**2+r('109.573')*Q+r('725.316')
E=r('2.015')*Q+r('.5')
l2=r(693147,10**6)
def coeff_nonneg(p):
    assert all(v>=0 for v in s.Poly(s.expand(p),Q).all_coeffs()),p
# Coefficient ledger for the exact split integrals, retaining negative terms.
checks=[r('6.05')*Q+r('158.745')-(C+4*B),r('5.048')*Q**2+r('152.085')*Q+r('1731.270')-(D+8*C),r('5.254')*Q**2+r('121.765')*Q+r('939.260')-(C/l2+D/(2*l2*l2)),4*B+2*C-(r('11.364')*Q+r('284.488')),8*C+2*D-(r('10.096')*Q**2+r('261.658')*Q+r('2456.585')),r('80.768')*Q**2+r('1753.168')*Q+r('11605.056')-16*D,3*Q+3-(r('1.45')*E+r('1.45'))]
for v in checks: coeff_nonneg(v)
# Signed residual: log L <=3 exp(L/4)/L. Lower bounds .67 and .113
# for exp(L/4)/L and exp(L/4)/L^2 by calculus minima at L=4,8.
# normalization |li(2)-2/log2|/phi <=1.45 is a separate input.
P=r('11.364')*Q+r('284.488')-3*E
Z=r('10.096')*Q**2+r('261.658')*Q+r('2456.585')
coeff_nonneg(P)
rem=3*Q+3+r('1.45')*R-r('.67')*P-r('.113')*Z
coeff_nonneg(-r('237.934')-rem)
print('PASS 7 coefficient comparisons; signed remainder <= -237.934 for Q>=0')
print('signed remainder polynomial:',s.expand(rem))
# Compare R against original piecewise R1: small range Q<=13;
# medium Q>=12 and large Q>=12, log Q>=0.
assert r('263.886')-r('108.563')-r('.5')*13>0
for lead in (r('1.858'),r('.603')):
    U=s.symbols('U',nonnegative=True)
    p=lead*Q**2-r('.5')*Q-r('3.937')
    assert all(v>0 for v in s.Poly(p.subs(Q,U+12),U).all_coeffs())
# exp(12)<400000<exp(13), use e bounds.
assert e1**12<400000<e0**13
print('PASS all 3 R1 region comparisons; conditional on prior analytic inputs')
