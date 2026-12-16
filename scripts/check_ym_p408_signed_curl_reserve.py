#!/usr/bin/env python3
"""Exact arithmetic for the P.408 signed curl-reserve BIDI middle.

The middle combines a flat physical floor and a signed Wilson-defect lower
bound on the same witness.  It verifies the surviving margin before the
marked-normalization/Gram transport.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Bałaban, DOI
10.1007/BF01240355; DASHI BalabanP408WilsonSignedCurlReserveExact.agda.
"""

from fractions import Fraction as Q


checks = 0


def check(value, label):
    global checks
    assert value, label
    checks += 1


p33 = Q(1, 32)
sharp = Q(13, 196608)
margin = p33 - sharp
check(margin == Q(6131, 196608), "P.33 minus Wilson defect budget")
check(margin > 0, "surviving signed curl margin is positive")

for norm in (Q(1), Q(3, 7), Q(19, 5), Q(2) ** 12):
    for flat_slack in (Q(0), Q(1, 97), Q(11, 31)):
        flat = p33 * norm + flat_slack
        defect = -sharp * norm
        energy = flat + defect
        check(p33 * norm <= flat, "flat curl floor")
        check(-sharp * norm <= defect, "signed Wilson defect floor")
        check(margin * norm <= energy, "same-witness reserve")

print(f"P408 signed curl reserve: {checks} exact rational checks PASS")
print("scope: flat physical floor + signed Wilson defect on one witness")
print("remaining: divergence/physical-floor producer and marked Gram identification")
