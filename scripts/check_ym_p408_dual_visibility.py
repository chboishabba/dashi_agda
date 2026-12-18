#!/usr/bin/env python3
"""Exact finite audit for the P.408 original-Wilson dual visibility weld.

This is a DASHI finite reconstruction, not a Wilson-measure proof.  It checks
the three algebraic hypotheses needed to turn a physical quadratic floor into
the P.408 Moore--Penrose cost, and supplies exact counterexamples when one is
omitted:

  m = L h                 response factorisation;
  C = L L^T               feature metric identity;
  h in im(L^T)            adjoint-range condition.

The physical estimate delta*D <= h^T h is not enough by itself.  The target
is delta*D <= m^T C^+ m.  Source attribution for the underlying finite
linear-algebra conventions is recorded in the corresponding Agda surfaces:
Penrose, DOI 10.1017/S0305004100030401; Horn--Johnson, DOI
10.1017/CBO9781139020411.  The numerical fixtures below are new DASHI
negative controls, not claims about the continuum Wilson measure.
"""

from __future__ import annotations

import sympy as sp


Q = sp.Rational


def psd_pseudoinverse_cost(L: sp.Matrix, h: sp.Matrix) -> sp.Expr:
    """Return (Lh)^T (LL^T)^+ (Lh) exactly."""
    C = L * L.T
    m = L * h
    return (m.T * C.pinv() * m)[0]


def assert_equal(lhs: sp.Expr, rhs: sp.Expr, label: str) -> None:
    if sp.simplify(lhs - rhs) != 0:
        raise AssertionError(f"{label}: {lhs} != {rhs}")


def main() -> None:
    checks = 0

    # Full weld: L is a rectangular feature map and h is in im(L^T).
    L = sp.Matrix([[1, 0], [0, 2], [1, 2]])
    h = L.T * sp.Matrix([Q(1, 3) / 2, Q(-2, 1) / 2, Q(1, 1) / 2])
    cost = psd_pseudoinverse_cost(L, h)
    assert_equal(cost, (h.T * h)[0], "adjoint-range pseudoinverse identity")
    checks += 1

    # A physical Dirichlet floor then transports exactly when the full weld is
    # present.  Use a deliberately non-unit relative normalization.
    delta, D = Q(1, 7), Q(7, 4)
    h_energy = (h.T * h)[0]
    if not delta * D <= h_energy:
        raise AssertionError("full-weld floor fixture is not admissible")
    if not delta * D <= cost:
        raise AssertionError("full-weld reserve did not reach the P.408 cost")
    checks += 2

    # Failure mode 1: P.33 energy alone says nothing about the response
    # vector.  Keep the same physical h and metric, but use an unconnected
    # zero response.  This is the exact logical gap behind a scalar relabel.
    C = L * L.T
    disconnected_m = sp.zeros(L.rows, 1)
    disconnected_cost = (disconnected_m.T * C.pinv() * disconnected_m)[0]
    if delta * D <= disconnected_cost:
        raise AssertionError("response-factorisation negative control failed")
    checks += 1

    # Failure mode 2: m=Lh without C=LL^T is still insufficient.  A scaled
    # feature metric changes the Moore--Penrose cost while leaving the
    # physical quadratic unchanged.
    one = sp.Matrix([[1]])
    scaled_metric = sp.Matrix([[4]])
    one_h = sp.Matrix([[1]])
    scaled_m = one * one_h
    scaled_cost = (scaled_m.T * scaled_metric.pinv() * scaled_m)[0]
    if Q(1) <= scaled_cost:
        raise AssertionError("metric-identity negative control failed")
    checks += 1

    # Failure mode 3: even the metric and response identities do not make the
    # cost equal to the full physical energy if h has a component outside
    # im(L^T).  The cost is the projected energy.
    rank_one = sp.Matrix([[1, 0]])
    off_range_h = sp.Matrix([[1], [1]])
    projected_cost = psd_pseudoinverse_cost(rank_one, off_range_h)
    full_energy = (off_range_h.T * off_range_h)[0]
    assert_equal(projected_cost, Q(1), "projected dual cost")
    if not projected_cost < full_energy:
        raise AssertionError("adjoint-range negative control failed")
    checks += 2

    # A tiny rational sweep exercises the same identities without introducing
    # floating-point tolerance into the receipt.
    for a in range(-2, 3):
        for b in range(-2, 3):
            factor = sp.Matrix([[1, 0], [0, 2], [1, 2]])
            witness = factor.T * sp.Matrix([Q(a), Q(b), Q(a + b)])
            assert_equal(
                psd_pseudoinverse_cost(factor, witness),
                (witness.T * witness)[0],
                "rational adjoint-range sweep",
            )
            checks += 1

    print(f"P408 dual visibility audit: {checks} exact assertions PASS")


if __name__ == "__main__":
    main()
