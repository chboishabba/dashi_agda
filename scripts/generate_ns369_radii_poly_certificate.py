#!/usr/bin/env python3
"""Generate exact rational NS369 radii-polynomial certificates.

This is the external numerical boundary for
NS369VortexFossilRadiiPolyCertificateExact.agda.  It deliberately generates a
synthetic degree-two benchmark by default.  It does not claim to solve the
rotating tidal-Boussinesq PDE or to provide an Earth parameter witness.

The output is JSON containing the exact tuple

    (xbar, Y0, Z0, Z1, Z2, r0, [I1], [I2], [I3])

with every rational represented by numerator/denominator pairs.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any


def q(value: Fraction | int) -> dict[str, Any]:
    value = Fraction(value)
    return {
        "numerator": value.numerator,
        "denominator": value.denominator,
        "text": f"{value.numerator}/{value.denominator}",
    }


def interval(lower: Fraction, upper: Fraction) -> dict[str, Any]:
    if lower > upper:
        raise ValueError(f"invalid interval: {lower} > {upper}")
    return {"lower": q(lower), "upper": q(upper)}


@dataclass(frozen=True)
class Channel:
    name: str
    center: Fraction
    error: Fraction
    threshold: Fraction

    def enclosure(self) -> dict[str, Any]:
        lower = self.center - self.error
        upper = self.center + self.error
        if lower > self.threshold:
            sign = "projectionPositive"
            clear = True
        elif upper < -self.threshold:
            sign = "projectionNegative"
            clear = True
        else:
            sign = "projectionNeutral"
            clear = False
        return {
            "name": self.name,
            "center": q(self.center),
            "error": q(self.error),
            "interval": interval(lower, upper),
            "threshold": q(self.threshold),
            "threshold_clear": clear,
            "quantized_sign": sign,
        }


def synthetic_linear_certificate() -> dict[str, Any]:
    # Small exact benchmark.  These values are deliberately synthetic:
    # they exercise the certificate pipeline and are not mantle data.
    cutoffs = {"K": 1, "L": 2, "N": 1}
    nu = Fraction(2)
    Y0 = Fraction(1, 1000)
    Z0 = Fraction(1, 10)
    Z1 = Fraction(1, 10)
    Z2 = Fraction(1, 10)
    radius = Fraction(1, 100)

    polynomial = Y0 + (Z0 + Z1 - 1) * radius + Z2 * radius * radius

    i1_center = Fraction(1)
    i2_center = Fraction(-1)
    i3_center = Fraction(1)
    xbar_norm = Fraction(1)
    i1_norm = Fraction(1, 10)
    i2_norm = Fraction(1, 10)
    helicity_constant = Fraction(1, 10)

    i1_error = i1_norm * radius
    i2_error = i2_norm * radius
    i3_error = helicity_constant * (
        2 * xbar_norm * radius + radius * radius
    )

    channels = [
        Channel("I1", i1_center, i1_error, Fraction(1, 2)),
        Channel("I2", i2_center, i2_error, Fraction(1, 2)),
        Channel("I3", i3_center, i3_error, Fraction(1, 2)),
    ]
    channel_output = [channel.enclosure() for channel in channels]

    if not radius > 0:
        raise ValueError("radius must be positive")
    if not nu > 1:
        raise ValueError("nu must exceed one")
    if not polynomial < 0:
        raise ValueError(f"radii polynomial is not negative: {polynomial}")
    if not all(item["threshold_clear"] for item in channel_output):
        raise ValueError("one or more channel intervals failed threshold clearance")

    return {
        "schema": "ns369.radii_poly_certificate.v1",
        "status": "synthetic-linear-benchmark",
        "physical_promotion": False,
        "source_note": (
            "Synthetic degree-two benchmark only; replace this generator's "
            "inputs with validated Galerkin/interval output before physical use."
        ),
        "xbar": {
            "basis": "Fourier-Chebyshev-spherical-harmonic",
            "support": cutoffs,
            "coefficients": [
                {
                    "field": "poloidal",
                    "k": 1,
                    "ell": 2,
                    "m": 2,
                    "n": 0,
                    "value": q(Fraction(1, 10)),
                },
                {
                    "field": "toroidal",
                    "k": -1,
                    "ell": 2,
                    "m": -2,
                    "n": 0,
                    "value": q(Fraction(1, 10)),
                },
                {
                    "field": "temperature",
                    "k": 1,
                    "ell": 2,
                    "m": 2,
                    "n": 0,
                    "value": q(Fraction(1, 20)),
                },
                {
                    "field": "composition",
                    "k": 0,
                    "ell": 2,
                    "m": 0,
                    "n": 0,
                    "value": q(Fraction(1, 10)),
                },
                {
                    "field": "phase",
                    "k": 0,
                    "ell": 2,
                    "m": 0,
                    "n": 0,
                    "value": q(Fraction(1, 10)),
                },
            ],
        },
        "radii_poly_input": {
            "cutoffs": cutoffs,
            "nu": q(nu),
            "Y0": q(Y0),
            "Z0": q(Z0),
            "Z1": q(Z1),
            "Z2": q(Z2),
            "r0": q(radius),
            "I1_dual_norm": q(i1_norm),
            "I2_dual_norm": q(i2_norm),
            "helicity_constant": q(helicity_constant),
            "I1_center": q(i1_center),
            "I2_center": q(i2_center),
            "I3_center": q(i3_center),
            "xbar_norm": q(xbar_norm),
            "thresholds": {
                "tau1": q(Fraction(1, 2)),
                "tau2": q(Fraction(1, 2)),
                "tau3": q(Fraction(1, 2)),
            },
        },
        "radii_polynomial": {
            "formula": "Y0 + (Z0 + Z1 - 1) r0 + Z2 r0^2",
            "value": q(polynomial),
            "negative": polynomial < 0,
        },
        "channels": channel_output,
        "all_thresholds_clear": all(
            item["threshold_clear"] for item in channel_output
        ),
        "proof_obligations": [
            "radius > 0",
            "nu > 1",
            "radii polynomial < 0",
            "I1 interval avoids +/- tau1",
            "I2 interval avoids +/- tau2",
            "I3 interval avoids +/- tau3",
            "external Galerkin residual and tail bounds are validated",
        ],
        "agda_adapter": {
            "module": "DASHI.Physics.Closure.NS369VortexFossilRadiiPolyCertificateExact",
            "constructor": "radiiPolyCertificate",
            "channel_constructor": "rationalChannelEnclosure",
            "promotion": (
                "Instantiate Agda proof fields only after independently "
                "validating the exported rational inequalities."
            ),
        },
    }


def _agda_rational(value: Fraction) -> str:
    value = Fraction(value)
    if value == 0:
        return "0ℚ"
    magnitude = f"(+ {abs(value.numerator)}) / {value.denominator}"
    if value < 0:
        return f"(0ℚ - {magnitude})"
    return magnitude


def emit_agda_adapter(certificate: dict[str, Any], module_name: str) -> str:
    """Emit exact RadiiPolyInput data plus a reducible input-check theorem.

    The proof-carrying strict inequalities and channel interval proofs remain
    separate fields in the Agda certificate.  This adapter deliberately emits
    the data and the decidable input check; it never inserts postulates.
    """
    values = certificate["radii_poly_input"]
    cutoffs = values["cutoffs"]

    def fraction_from_json(value: dict[str, Any]) -> Fraction:
        return Fraction(value["numerator"], value["denominator"])

    thresholds = values["thresholds"]
    return f"""module {module_name} where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational using (ℚ; 0ℚ; _-_; _/_)
open import Data.Integer.Base using (+_)
import DASHI.Physics.Closure.NS369VortexFossilRadiiPolyCertificateExact as C

syntheticRadiiPolyInput : C.RadiiPolyInput
syntheticRadiiPolyInput =
  C.radiiPolyInput
    {cutoffs["K"]} {cutoffs["L"]} {cutoffs["N"]}
    {_agda_rational(fraction_from_json(values["nu"]))}
    {_agda_rational(fraction_from_json(values["Y0"]))}
    {_agda_rational(fraction_from_json(values["Z0"]))}
    {_agda_rational(fraction_from_json(values["Z1"]))}
    {_agda_rational(fraction_from_json(values["Z2"]))}
    {_agda_rational(fraction_from_json(values["r0"]))}
    {_agda_rational(fraction_from_json(values["I1_dual_norm"]))}
    {_agda_rational(fraction_from_json(values["I2_dual_norm"]))}
    {_agda_rational(fraction_from_json(values["helicity_constant"]))}
    {_agda_rational(fraction_from_json(values["I1_center"]))}
    {_agda_rational(fraction_from_json(values["I2_center"]))}
    {_agda_rational(fraction_from_json(values["I3_center"]))}
    {_agda_rational(fraction_from_json(values["xbar_norm"]))}
    {_agda_rational(fraction_from_json(thresholds["tau1"]))}
    {_agda_rational(fraction_from_json(thresholds["tau2"]))}
    {_agda_rational(fraction_from_json(thresholds["tau3"]))}

syntheticRadiiPolyInputChecks :
  C.verifyRadiiPolyInput syntheticRadiiPolyInput ≡ true
syntheticRadiiPolyInputChecks = refl

syntheticRadiiPolyCertificate : C.RadiiPolyCertificate
syntheticRadiiPolyCertificate =
  C.verifyRadiiPolyInput→Certificate
    syntheticRadiiPolyInput syntheticRadiiPolyInputChecks
"""

def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--mode",
        choices=["synthetic-linear"],
        default="synthetic-linear",
    )
    parser.add_argument("--output", type=Path)
    parser.add_argument("--emit-agda", type=Path)
    parser.add_argument("--agda-module", default="NS369VortexFossilSyntheticBenchmarkWitness")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()

    certificate = synthetic_linear_certificate()
    if args.self_test:
        assert certificate["radii_polynomial"]["value"]["text"] == "-699/100000"
        assert certificate["radii_polynomial"]["negative"] is True
        assert certificate["all_thresholds_clear"] is True

    payload = json.dumps(certificate, indent=2, sort_keys=True) + "\n"
    if args.emit_agda:
        args.emit_agda.write_text(
            emit_agda_adapter(certificate, args.agda_module), encoding="utf-8"
        )
    if args.output:
        args.output.write_text(payload, encoding="utf-8")
    else:
        print(payload, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
