#!/usr/bin/env python3
"""Conditional NV-diamond qutrit benchmark and r^-3 SNR audit.

This computes ordinary magnetic-dipole sensitivity only. It does not infer a
Hopf force, a biological signal, or a remote-detection capability.
"""
from __future__ import annotations
import argparse, json, math
from pathlib import Path

MU0_OVER_4PI = 1e-7

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("benchmark_json", type=Path)
    ap.add_argument("--moment-a-m2", type=float, default=None)
    ap.add_argument("--noise-tesla", type=float, default=None)
    ap.add_argument("--distances-m", type=float, nargs="+",
                    default=[0.01, 0.02, 0.05, 0.10, 0.50, 1.0, 100.0])
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    data = json.loads(args.benchmark_json.read_text())
    c = float(data["si_anchors"]["c_m_s"])
    omega = 2.0 * math.pi * 2.87e9
    result = {
        "schema": "Atom369HopfNVDiamondRSNRAudit",
        "status": "conditional-ordinary-magnetostatics-only",
        "nv": {"omega_rad_s": omega, "phi_m": c / omega,
               "double_quantum": True},
        "assumptions": {
            "field_model": "axial point magnetic dipole B = mu0/(4*pi)*2*m/r^3",
            "source_moment_A_m2": args.moment_a_m2,
            "receiver_noise_tesla": args.noise_tesla,
            "hopf_signal_inferred": False,
            "remote_biological_claim": False
        },
        "rows": []
    }
    if args.moment_a_m2 is not None and args.noise_tesla is not None:
        for r in args.distances_m:
            field = 2.0 * MU0_OVER_4PI * args.moment_a_m2 / r**3
            result["rows"].append({"distance_m": r, "dipole_field_T": field,
                                   "snr_per_sample": field / args.noise_tesla})
    else:
        result["status"] = "conditional-input-required"
        result["note"] = "Supply --moment-a-m2 and --noise-tesla; no source or sensor value is guessed."
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end="")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
