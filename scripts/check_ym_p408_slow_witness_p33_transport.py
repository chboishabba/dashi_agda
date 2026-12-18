#!/usr/bin/env python3
"""Exact slow-witness transport from the P.33 D-floor to M+epsilon.

On the literal BC5 witness, M = D + E/4.  If the backward slow witness
supplies E <= r D and the regularizer supplies epsilon <= eta D, then

    delta (M + epsilon)
      <= delta (1 + r/4 + eta) D.

Thus any physical P.33 floor p D <= m^T C^dagger m transports to the literal
M+epsilon denominator whenever delta(1+r/4+eta) <= p.  This is an exact
same-witness arithmetic weld; it does not assert the Wilson floor or the
signed residual estimate.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Luescher, DOI
10.1007/BF01614090; DASHI P.408/GB1 and P.33 surfaces.
"""

from fractions import Fraction as Q


checks = 0


def check(value, label):
    global checks
    assert value, label
    checks += 1


p33 = Q(1, 32)
eta = Q(1, 16)

# Each row is an admissible slow-witness ratio v, with r=(1-v)^2/v.
for v in (Q(9, 10), Q(99, 100), Q(999, 1000), Q(9999, 10000)):
    ratio = (1 - v) ** 2 / v
    denominator_factor = 1 + ratio / 4 + eta
    # Leave a strict margin below the physical P.33 floor.
    delta = p33 / denominator_factor * Q(9, 10)
    check(delta * denominator_factor < p33,
          "slow-witness delta stays below the P.33 floor")

    for D in (Q(1, 7), Q(1), Q(13, 5), Q(10**6, 3)):
        E = ratio * D
        epsilon = eta * D
        M = D + E / 4
        literal = M + epsilon
        gram = p33 * D
        check(delta * literal <= gram,
              "literal M+epsilon reserve follows from physical D-floor")
        for residual in (Q(0), Q(1, 100000), gram / 10):
            check(delta * literal - residual <= gram,
                  "signed residual remains below the same Gram cost")

# The transport is homogeneous in D.  Rescaling the same witness cannot
# change the admissible delta.
D = Q(37, 11)
ratio = Q(1, 1000)
delta = p33 / (1 + ratio / 4 + eta) * Q(9, 10)
left = delta * (D + ratio * D / 4 + eta * D)
right = p33 * D
check(left < right, "transport is strict under the chosen margin")

source = open("DASHI/Physics/YangMills/BalabanP408SlowWitnessP33TransportExact.agda", encoding="utf-8").read()
check("slowWitnessP33ToLiteralWithResidual" in source,
      "signed-residual slow-witness theorem is present")
print(f"P408 slow-witness P33-to-M+epsilon transport: {checks} exact checks PASS")
print("scope: same witness, GB1 E/D ratio, epsilon/D budget, literal denominator")
print("scope extension: signed residual is retained on the same literal reserve")
print("remaining: cutoff-uniform Wilson floor, physical projection, literal response")
