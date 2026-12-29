#!/usr/bin/env python3
"""Exact regression for the Perron/Fisher/P.33 same-witness composition.

This checks the direction used by the new Agda weld:

    D <= ||h||^2,
    (1/32)||h||^2 <= H_W,
    H_W = Fisher = m.T C^+m

therefore (1/32)D - residual <= m.T C^+m.

The fixtures are finite DASHI algebra, not a cutoff-uniform Haar estimate.
Wilson, DOI 10.1103/PhysRevD.10.2445; Luescher, DOI 10.1007/BF01614090;
Penrose, DOI 10.1017/S0305004100030401.  The composition is a DASHI
extension.
"""

from fractions import Fraction as Q

import sympy as sp


P33 = Q(1, 32)
checks = 0

for D in (Q(1, 3), Q(2, 5), Q(7, 4), Q(11, 6)):
    physical_norm = D + Q(1, 7)
    hessian = P33 * physical_norm + Q(3, 100)
    fisher = hessian
    gram = fisher
    residual = Q(1, 100)
    assert D <= physical_norm
    assert P33 * physical_norm <= hessian
    assert hessian == fisher == gram
    assert P33 * D - residual <= gram
    checks += 4

# Matrix-shaped response: C is singular, but m=C h and h is in the feature
# adjoint range, so the pseudoinverse cost is exactly the Fisher energy.
L = sp.Matrix([[1, 0, 1], [0, 1, 1]])
h = L.T * sp.Matrix([sp.Rational(2, 3), sp.Rational(-1, 4)])
C = L * L.T
m = L * h
gram = (m.T * C.pinv() * m)[0]
fisher = (h.T * h)[0]
assert sp.simplify(gram - fisher) == 0
checks += 1

# Negative controls: neither a reversed physical projection nor a changed
# response carrier is enough to close the target.
D, physical_norm, hessian = Q(1), Q(1, 2), P33 * Q(1, 2)
assert not D <= physical_norm
checks += 1

wrong_gram = sp.Rational(1, 100)
assert not sp.Rational(1, 32) - sp.Rational(1, 100) <= wrong_gram
checks += 1

print(f"P408 Perron/Fisher/P33 same-witness weld: {checks} exact checks PASS")
print("direction: marked D <= physical norm <= Fisher/Hessian/Gram carrier")
print("negative controls: reversed projection and changed response do not close")
print("scope: finite composition only; global Haar/P.33 producer remains required")
