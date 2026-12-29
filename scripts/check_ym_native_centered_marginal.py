#!/usr/bin/env python3
"""Exact regression for the native centered Wilson cross marginal.

This is a DASHI finite reconstruction of
``YMClayNativeEffectiveRefinementCenteredSourceExact`` and
``YMClayE1NativeCenteredRefinementApplicationExact``.  It checks the signed
cross numerator, its zero-mass centering, the local marginal readout, and the
absolute centered bound on one unchanged fine/bare carrier.

It deliberately does not claim cutoff decay.  The regression is a guard
against replacing the source-native marginal by a global total-variation
surrogate.
"""

from fractions import Fraction as Q
from itertools import product


def expect(weight, value):
    return sum(weight[state] * value(state) for state in weight)


def main():
    # Two retained local states x and two interacting spectator states z.
    states = list(product((0, 1), repeat=2))
    coarse = (0, 1)
    fine = {(x, z): Q(1 + 2 * x + z) for x, z in states}
    bare = {x: Q(2 + x) for x in coarse}

    z_f = sum(fine.values())
    z_b = sum(bare.values())
    effective = {x: sum(fine[x, z] for z in (0, 1)) for x in coarse}
    cross = {x: z_b * effective[x] - z_f * bare[x] for x in coarse}

    def f(x):
        return Q(1 + 3 * x)

    c = Q(2)
    numerator = sum(cross[x] * f(x) for x in coarse)
    centered = sum(cross[x] * (f(x) - c) for x in coarse)
    mass = sum(cross.values())
    bound = sum(abs(cross[x]) * abs(f(x) - c) for x in coarse)

    # Literal fine/bare numerator cross factor.
    fine_num = sum(fine[x, z] * f(x) for x, z in states)
    bare_num = sum(bare[x] * f(x) for x in coarse)
    factor = fine_num * z_b - bare_num * z_f

    checks = [
        (effective == {0: Q(3), 1: Q(7)}, "spectator integration"),
        (mass == 0, "centered cross mass"),
        (numerator == centered, "constant-shift cancellation"),
        (numerator == factor, "fine/bare cross factor"),
        (abs(numerator) <= bound, "absolute centered marginal bound"),
        (numerator != 0, "nontrivial residual retained"),
    ]
    for passed, label in checks:
        if not passed:
            raise AssertionError(label)

    print(f"{len(checks)} exact native centered-marginal checks PASS")
    print(f"cross mass = {mass}; signed residual = {numerator}; bound = {bound}")
    print("scope: same-source finite local marginal algebra; uniform tail remains open")


if __name__ == "__main__":
    main()
