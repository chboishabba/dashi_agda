#!/usr/bin/env python3
"""Exact negative control for the P33-Hessian -> KKT-Gram inference.

This is a logical direction check, not a Wilson counterexample.  The existing
P33 tangent is constraint-kernel data, while the KKT pseudoinverse energy is
the energy of a constraint image.  A positive tangent Hessian therefore does
not manufacture a positive Gram reserve without a separate physical
identification of the response m.
"""

from fractions import Fraction as Q


checks = 0


def check(condition, message):
    global checks
    if not condition:
        raise AssertionError(message)
    checks += 1


# One-dimensional exact KKT model.  L=0 has K=LL*=0 and K†=0.  The tangent
# h is nonzero but lies in ker L, exactly as a constrained P33 tangent does.
L = Q(0)
h = Q(1)
m = L * h
gram_pseudoinverse = Q(0)
gram_energy = m * gram_pseudoinverse * m
hessian_floor = Q(1, 32) * h * h
D = Q(1)
delta = Q(1, 32)

check(m == 0, "kernel tangent has zero constraint image")
check(gram_energy == 0, "zero Gram image has zero pseudoinverse energy")
check(hessian_floor > 0, "P33-style tangent Hessian floor remains positive")
check(not (delta * D <= gram_energy),
      "P33 Hessian floor must not be relabelled as a Gram reserve")

# The genuine KKT theorem has the opposite safe direction: Gram image energy
# is bounded above by the state norm.  It does not supply the needed lower
# coercivity on D.
state_norm_sq = h * h
check(gram_energy <= state_norm_sq, "KKT contraction direction")

print(f"{checks} exact P33/KKT direction checks PASS")
print("P33 Hessian -> m^T C† m lower-bound inference: REFUSED")
print("a separate same-object physical response definition is required")
