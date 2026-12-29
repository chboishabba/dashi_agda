#!/usr/bin/env python3
"""FRC phase-coupling sweep with an explicit ordinary-MHD null lane.

The native plasma model is supplied by existing MHD/FRC owners. This script
only evaluates the declared candidate phase channel and coherence filter; it
does not solve confinement, Lawson, burn, or plant economics.
"""
from __future__ import annotations
import argparse, json, math
from pathlib import Path

def lock_order(omega_drive: float, collision_rate: float) -> float:
    if omega_drive < 0 or collision_rate < 0:
        raise ValueError("rates must be non-negative")
    return omega_drive / (omega_drive + collision_rate) if omega_drive + collision_rate else 0.0

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--density", type=float, default=1e20)
    ap.add_argument("--temperature-kev", type=float, default=10.0)
    ap.add_argument("--current-a-m2", type=float, default=1e6)
    ap.add_argument("--magnetic-t", type=float, default=1.0)
    ap.add_argument("--pressure-pa", type=float, default=1e5)
    ap.add_argument("--phi-m", type=float, default=5.1904017028161055e-3)
    ap.add_argument("--r-phase-s-1", type=float, nargs="+", default=[0.0])
    ap.add_argument("--drive-s-1", type=float, default=1.0)
    ap.add_argument("--collision-s-1", type=float, default=1.0)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    c_lock = lock_order(args.drive_s_1, args.collision_s_1)
    rows = []
    for r_phase in args.r_phase_s_1:
        ordinary_force_density = args.current_a_m2 * args.magnetic_t
        phase_force_density = c_lock * args.density * args.phi_m * r_phase
        rows.append({
            "R_phase_s^-1": r_phase,
            "C_lock": c_lock,
            "ordinary_J_cross_B_N_m3": ordinary_force_density,
            "candidate_phase_force_density_N_m3": phase_force_density,
            "ordinary_limit_exact_input": r_phase == 0.0,
            "promotion": False
        })
    result = {
        "schema": "Atom369HopfFRCMHDSweep",
        "status": "conditional-candidate-channel",
        "native_model": "existing MHD/Navier-Stokes/FRC owners",
        "inputs": vars(args) | {"output": None if args.output is None else str(args.output)},
        "rows": rows,
        "gates": {
            "transport_solved": False, "stability_solved": False,
            "burn_calibrated": False, "energy_momentum_receipt": False,
            "R_phase_zero_recovery_required": True
        }
    }
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end="")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
