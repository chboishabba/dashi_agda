#!/usr/bin/env python3
"""Parameterised Atom369-Hopf feasibility sweep.

Exact SI defaults are filled from the repository anchors c, Cs-133, and h.
Model-specific values, noise, and platform performance remain fail-closed.
Supply a JSON configuration with authoritative values for those fields.

R_phase is represented by two calibrated scalar projections:
  rphase_rate_hz: phase-curl contribution to internal phase rate [s^-1]
  rphase_accel_m_s2: centre-of-mass acceleration [m s^-2]
The tensor-to-scalar projection is part of the experimental calibration.
"""

from __future__ import annotations
import argparse
import csv
import json
import math
import sys
from pathlib import Path
from typing import Any


C_M_S = 299_792_458.0
CS133_HZ = 9_192_631_770.0
PLANCK_J_S = 6.626_070_15e-34


def apply_si_defaults(params: dict[str, Any]) -> dict[str, Any]:
    """Fill only values derivable from exact repo SI anchors."""
    result = dict(params)
    result.setdefault("omega0_hz", CS133_HZ)
    result.setdefault("Phi_m", C_M_S / (2.0 * math.pi * CS133_HZ))
    result.setdefault("carrier_mass_kg", PLANCK_J_S * CS133_HZ / (C_M_S * C_M_S))
    return result

REQUIRED = [
    "kappa", "Phi_m", "omega0_hz", "rphase_rate_hz",
    "rphase_accel_m_s2", "interrogation_time_s", "drive_frequency_hz",
    "spectral_gap_hz", "drive_matrix_element", "carrier_mass_kg",
    "geometry_gain", "temperature_K", "decoherence_rate_hz",
    "lock_bandwidth_hz",
]

OPTIONAL_MODEL = ["eta", "drive_rate_rad_s", "decoherence_rate_rad_s"]


def as_float(value: Any, name: str) -> float:
    if value is None:
        raise ValueError(f"{name} is UNSUPPLIED")
    result = float(value)
    if not math.isfinite(result):
        raise ValueError(f"{name} is not finite")
    return result

def evaluate(params: dict[str, Any], thresholds: dict[str, Any]) -> dict[str, Any]:
    params = apply_si_defaults(params)\n    values = {name: as_float(params.get(name), name) for name in REQUIRED}
    clock_noise = as_float(thresholds.get("clock_fractional_noise"), "clock_fractional_noise")
    acceleration_noise = as_float(
        thresholds.get("acceleration_noise_m_s2"), "acceleration_noise_m_s2"
    )
    flux_uncertainty = as_float(
        thresholds.get("momentum_flux_uncertainty_kg_m_s"),
        "momentum_flux_uncertainty_kg_m_s",
    )
    omega0_rad_s = 2.0 * math.pi * values["omega0_hz"]\n    eta = float(params.get("eta", 0.0) or 0.0)\n    drive_rate_rad_s = float(params.get("drive_rate_rad_s", 0.0) or 0.0)\n    decoherence_rate_rad_s = float(params.get("decoherence_rate_rad_s", 0.0) or 0.0)\n    derived_gap_rad_s = (24.0 / math.sqrt(math.pi)) * omega0_rad_s * (eta ** 0.75) * math.exp(-(8.0 / 3.0) * math.sqrt(2.0 * eta)) if eta > 0.0 else 0.0\n    derived_lock_rad_s = (2.0 * drive_rate_rad_s * math.sqrt(1.0 - (decoherence_rate_rad_s / drive_rate_rad_s) ** 2) if drive_rate_rad_s > decoherence_rate_rad_s > 0.0 else 0.0)\n    bcrit_inv_m = 3.0 / (4.0 * values["kappa"] * values["Phi_m"]) if values["kappa"] != 0.0 else math.inf\n    phase_rate = values["rphase_rate_hz"] * values["geometry_gain"]
    fractional_shift = phase_rate / values["omega0_hz"]
    acceleration = values["rphase_accel_m_s2"] * values["geometry_gain"]
    impulse = acceleration * values["carrier_mass_kg"] * values["interrogation_time_s"]
    critical_drive_ratio = values["drive_matrix_element"] / values["spectral_gap_hz"]
    adiabatic = values["drive_frequency_hz"] < values["spectral_gap_hz"]
    locked = (
        values["lock_bandwidth_hz"] > values["decoherence_rate_hz"]
        and adiabatic
    )
    clock_detectable = abs(fractional_shift) > clock_noise
    acceleration_detectable = abs(acceleration) > acceleration_noise
    momentum_closed = abs(impulse) > flux_uncertainty
    status = (
        "candidate"
        if adiabatic and locked and (clock_detectable or acceleration_detectable)
        else "below-threshold-or-not-locked"
    )
    return {
        **values,
        "phase_rate_hz": phase_rate,\n        "omega0_rad_s": omega0_rad_s,\n        "eta": eta,\n        "derived_gap_rad_s": derived_gap_rad_s,\n        "derived_gap_hz": derived_gap_rad_s / (2.0 * math.pi),\n        "derived_lock_rad_s": derived_lock_rad_s,\n        "derived_lock_hz": derived_lock_rad_s / (2.0 * math.pi),\n        "Bcrit_connection_inv_m": bcrit_inv_m,
        "fractional_shift": fractional_shift,
        "acceleration_m_s2": acceleration,
        "impulse_kg_m_s": impulse,
        "critical_drive_ratio": critical_drive_ratio,
        "adiabatic": adiabatic,
        "locked": locked,
        "clock_detectable": clock_detectable,
        "acceleration_detectable": acceleration_detectable,
        "momentum_flux_exceeds_uncertainty": momentum_closed,
        "status": status,\n        "formula_status": "conditional harmonic/WKB model; validate against exact Mathieu/Galerkin spectrum",
    }

def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("config", type=Path, help="JSON configuration")
    parser.add_argument("--csv", type=Path, default=Path("atom369_hopf_sweep.csv"))
    parser.add_argument("--json", type=Path, default=Path("atom369_hopf_sweep.json"))
    args = parser.parse_args()
    document = json.loads(args.config.read_text())
    thresholds = document.get("thresholds", {})
    configurations = document.get("configurations", [])
    if not configurations:
        print("No configurations supplied; refusing to invent platform parameters.", file=sys.stderr)
        return 2
    rows = []
    for item in configurations:
        platform = item.get("platform", "unlabelled")
        try:
            row = evaluate(item.get("parameters", {}), thresholds)
            row["platform"] = platform
        except ValueError as exc:
            row = {"platform": platform, "status": "undetermined", "reason": str(exc)}
        rows.append(row)
    fieldnames = sorted({key for row in rows for key in row})
    with args.csv.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(rows)
    args.json.write_text(json.dumps({"thresholds": thresholds, "results": rows}, indent=2))
    for row in rows:
        print(row["platform"], row["status"])
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
