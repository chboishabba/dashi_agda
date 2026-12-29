#!/usr/bin/env python3
"""Exact finite arithmetic checks for YM source-first Steps 1--3.

The shell identity and elementary log inequalities are checked numerically
with rational shell sums plus conservative floating evaluation. Physical
Wilson localization and CMP116 source identification remain separate gates.
"""
from __future__ import annotations
import argparse, json, math
from fractions import Fraction

def shell_partial(q: Fraction, n: int) -> Fraction:
    return sum(Fraction((r + 1) ** 3) * q ** r for r in range(n))

def shell_closed(q: Fraction) -> Fraction:
    return (1 + 4*q + q*q) / (1 - q) ** 4

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--q", type=float, default=math.exp(-1.0))
    ap.add_argument("--terms", type=int, default=200)
    ap.add_argument("--u", type=float, default=0.25)
    ap.add_argument("--v", type=float, default=0.5)
    args = ap.parse_args()
    if not (0.0 < args.q < 1.0 and args.terms > 0 and args.u >= 0 and args.v >= 0):
        raise ValueError("require 0<q<1, terms>0 and u,v>=0")
    q = Fraction(str(args.q))
    partial = shell_partial(q, args.terms)
    closed = shell_closed(q)
    shell_pass = partial <= closed
    lhs = math.log1p(args.u + args.v)
    rhs = math.log1p(args.u) + math.log1p(args.v)
    linear = math.log1p(args.v) <= args.v
    result = {
        "schema": "YMSourceFirstShellMixedLogFiniteReceipt",
        "dimension": 4,
        "shell_identity": "sum_(r>=0) (r+1)^3 q^r = (1+4q+q^2)/(1-q)^4",
        "shell_partial_le_closed": shell_pass,
        "shell_tail_bound": float(closed - partial),
        "mixed_log_subadditivity": lhs <= rhs + 1e-15,
        "log_le_linear": linear,
        "physical_pointwise_localization": False,
        "physical_shell_charge_payment": False,
        "continuum_mass_gap_promotion": False
    }
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0 if shell_pass and lhs <= rhs + 1e-15 and linear else 1

if __name__ == "__main__":
    raise SystemExit(main())
