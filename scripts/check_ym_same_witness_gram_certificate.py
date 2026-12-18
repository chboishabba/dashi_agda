#!/usr/bin/env python3
"""Exact checker for the P.408 same-witness middle certificate.

This is a finite rational certificate checker, not a Wilson-family proof. It
keeps the literal marked normalization D, the four moving residuals, and the
same Gram pair (C,m) in one object. The negative control intentionally fails
when only the normalization is changed.
"""

from __future__ import annotations

import sympy as sp


def gram_cost(C: sp.Matrix, m: sp.Matrix) -> sp.Rational:
    if C.rows != C.cols or m.rows != C.rows:
        raise ValueError("dimension mismatch")
    if C != C.T:
        raise ValueError("Gram matrix must be symmetric")
    return sp.factor((m.T * C.pinv() * m)[0])


def check_certificate(case: dict) -> None:
    D = sp.Rational(case["M"]) + sp.Rational(case["epsilon"])
    residual = sum(sp.Rational(case[k]) for k in
                   ("moving", "normalization", "collective", "ordered"))
    if D != sp.Rational(case["D"]):
        raise AssertionError("D is not the literal M+epsilon normalization")
    if residual != sp.Rational(case["residual"]):
        raise AssertionError("residual identity is not exact")
    if residual > sp.Rational(case["residual_rate"]) * D:
        raise AssertionError("residual budget exceeds the same D")
    cost = gram_cost(sp.Matrix(case["C"]), sp.Matrix(case["m"]))
    reserve = sp.Rational(case["delta"]) * D - residual
    if reserve > cost:
        raise AssertionError(f"same-witness reserve failed: {reserve} > {cost}")
    print(f"PASS {case['name']}: D={D}, residual={residual}, "
          f"reserve={reserve}, m^T C^dagger m={cost}")


def main() -> None:
    paid = {
        "name": "literal moving-mark certificate", "M": "7",
        "epsilon": "1", "D": "8", "moving": "1/16",
        "normalization": "1/32", "collective": "1/64", "ordered": "1/64",
        "residual": "1/8", "residual_rate": "1/32", "delta": "1/2",
        "C": [[1, 1], [1, 1]], "m": [2, 2],
    }
    check_certificate(paid)
    wrong_D = dict(paid)
    wrong_D.update(name="re-normalized surrogate (negative control)", D="16")
    try:
        check_certificate(wrong_D)
    except AssertionError as exc:
        print(f"PASS negative control: {exc}")
    else:
        raise AssertionError("surrogate normalization was incorrectly accepted")


if __name__ == "__main__":
    main()
