#!/usr/bin/env python3
"""Exact regression for the native original-Wilson dyadic residual split.

This mirrors the identities in
`YMClayE1OriginalDyadicRefinementSourceExact.agda`:

  E_f(f) - E_c(b)
    = [E_f(f) - E_f(b)] + [E_f(b) - E_c(b)]

and, with unnormalised numerators N and partitions Z,

  N_f(f) Z_c - N_c(b) Z_f
    = [E_f(b) - E_c(b)] Z_f Z_c.

The measures are the actual two members of one changing-cutoff family in this
calibration; no bare coarse replacement is introduced.  This proves only the
finite algebraic transport identity.  The uniform vanishing bound for the
normalized-measure residual remains the physical continuum input.
"""

from fractions import Fraction
from itertools import product


def weighted_expectation(weights, values):
    partition = sum(weights.values(), Fraction(0))
    value_at = values if callable(values) else lambda x: values[x]
    numerator = sum((weights[x] * value_at(x) for x in weights), Fraction(0))
    return numerator / partition, numerator, partition


def main():
    checks = 0
    fine_states = list(product((0, 1), repeat=3))
    coarse_states = list(product((0, 1), repeat=2))
    fine_weights = {
        state: Fraction(2 + sum(state), 37) for state in fine_states
    }
    coarse_weights = {
        state: Fraction(3 + 2 * state[0] + state[1], 23)
        for state in coarse_states
    }

    def fine_value(state):
        return Fraction(1 + 2 * state[0] - state[1] + 3 * state[2], 7)

    def coarse_value(state):
        return Fraction(2 + state[0] + 2 * state[1], 5)

    # The test is intentionally not projectively consistent: this isolates
    # the normalized-law residual instead of silently making it zero.
    fine_pullback = {state: coarse_value(state[:2]) for state in fine_states}
    fine_e, fine_n, fine_z = weighted_expectation(fine_weights, fine_value)
    fine_pullback_e, fine_pullback_n, _ = weighted_expectation(
        fine_weights, fine_pullback
    )
    coarse_e, coarse_n, coarse_z = weighted_expectation(
        coarse_weights, coarse_value
    )

    observable_residual = fine_e - fine_pullback_e
    measure_residual = fine_pullback_e - coarse_e
    full_residual = fine_e - coarse_e
    assert full_residual == observable_residual + measure_residual
    checks += 1

    # The cross numerator is formed from the transported coarse observable
    # on both sides, exactly as in the native module.
    cross = fine_pullback_n * coarse_z - coarse_n * fine_z
    factor = measure_residual * (fine_z * coarse_z)
    assert cross == factor
    checks += 1

    # Exact source transport kills the observable residual when the fine test
    # is literally the coarse test pulled through the block map.
    transported = {state: coarse_value(state[:2]) for state in fine_states}
    transported_e, _, _ = weighted_expectation(fine_weights, transported)
    assert transported_e - fine_pullback_e == 0
    checks += 1

    # Exercise the identity under several rational perturbations of both
    # original normalized measures, retaining positivity of each partition.
    for shift in range(1, 40):
        fw = {x: w + Fraction(shift, 101) for x, w in fine_weights.items()}
        cw = {x: w + Fraction(2 * shift, 113) for x, w in coarse_weights.items()}
        fe, fn, fz = weighted_expectation(fw, fine_value)
        fpe, _, _ = weighted_expectation(fw, fine_pullback)
        ce, cn, cz = weighted_expectation(cw, coarse_value)
        assert fe - ce == (fe - fpe) + (fpe - ce)
        _, fpn, _ = weighted_expectation(fw, fine_pullback)
        assert fpn * cz - cn * fz == (fpe - ce) * (fz * cz)
        checks += 2

    print(f"{checks} exact original-dyadic cross-factor checks PASS")
    print(f"observable residual = {observable_residual}")
    print(f"normalized-measure residual = {measure_residual}")
    print("scope: same-source finite residual algebra; uniform tail remains open")


if __name__ == "__main__":
    main()
