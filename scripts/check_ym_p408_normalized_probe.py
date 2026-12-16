#!/usr/bin/env python3
"""Exact P.408 scalar weld for a normalized same-witness dual probe.

This DASHI arithmetic regression checks the scalar step used by the
route-neutral BIDI interface in
``BalabanBidiPhysicalTransferGapExact.agda``:

    0 < R, R <= P, P^2 <= C*N, N <= R  ==>  R <= C.

R is the literal gross-margin reserve, P the physical dual pairing, C the
projected Gram cost, and N the squared norm of the same dual probe.  This is a
new DASHI check, not a source theorem; source provenance for the surrounding
construction is retained in the Agda module and Docs/SourceAttributionPolicy.md.
"""

from fractions import Fraction as Q
from itertools import product


def normalized_weld(reserve: Q, pairing: Q, cost: Q, probe: Q) -> bool:
    """The exact ordered-field implication used by the BIDI middle."""
    assert reserve > 0
    assert reserve <= pairing
    assert pairing * pairing <= cost * probe
    assert probe <= reserve
    assert cost >= 0
    # R² <= P² <= C*N <= C*R, followed by right cancellation using R>0.
    return reserve <= cost


def literal_reserve(gross: Q, marked: Q, residual: Q) -> Q:
    """Retain the literal moving-mark normalization M+epsilon."""
    return gross * marked - residual


def main() -> None:
    checks = 0
    vals = [Q(n, 4) for n in range(1, 17)]
    for reserve, pairing, cost, probe in product(vals, repeat=4):
        if reserve <= 0 or pairing < reserve or probe > reserve or cost < 0:
            continue
        if pairing * pairing <= cost * probe:
            assert normalized_weld(reserve, pairing, cost, probe)
            checks += 1

    # The physical spelling retains the moving M+epsilon normalization.
    gross = Q(3, 8)
    marked = Q(29, 8)
    residual = Q(1, 8)
    reserve = literal_reserve(gross, marked, residual)
    assert reserve > 0
    assert normalized_weld(reserve, reserve, reserve, reserve)
    checks += 1

    # Negative control: N <= beta*D alone does not close R <= C.
    reserve = Q(1)
    marked = Q(1)
    beta = Q(2)
    probe = beta * marked
    pairing = reserve
    cost = Q(1, 2)
    assert probe <= beta * marked
    assert pairing * pairing <= cost * probe
    assert cost < reserve
    checks += 1

    print(f"P408 normalized same-witness weld: {checks} exact checks PASS")


if __name__ == "__main__":
    main()
