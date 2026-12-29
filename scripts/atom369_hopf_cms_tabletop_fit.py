#!/usr/bin/env python3
"""CMS-Q2 to tabletop exclusion surface for the Atom369 parameter seam.

Input CSV must contain one measured observable column and one 1-sigma column.
The response factor F(Q2, Phi) is supplied explicitly by the chosen model
normalization. No response factor or anomaly is inferred from CMS data.
"""
from __future__ import annotations
import argparse
import csv
import json
import math
from pathlib import Path

def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--csv", required=True)
    p.add_argument("--value-column", default="value")
    p.add_argument("--sigma-column", default="uncertainty")
    p.add_argument("--q2-column", default="Q2")
    p.add_argument("--eta", type=float, required=True)
    p.add_argument("--rphase", type=float, required=True,
                   help="trial R_phase in rad/s")
    p.add_argument("--response-factor", type=float, required=True,
                   help="explicit F_CMS(Q2,Phi); never inferred")
    p.add_argument("--sigma-multiplier", type=float, default=5.0)
    p.add_argument("--omega0-rad-s", type=float, default=57759008871.57627)
    args = p.parse_args()

    rows = []
    with Path(args.csv).open(newline="") as fh:
        for row in csv.DictReader(fh):
            value = float(row[args.value_column])
            sigma = abs(float(row[args.sigma_column]))
            q2 = row.get(args.q2_column)
            limit = args.sigma_multiplier * sigma
            denominator = abs(args.eta * args.rphase * args.response_factor)
            kappa_bound = math.inf if denominator == 0 else limit / denominator
            rows.append({
                "Q2": q2,
                "measured_value": value,
                "one_sigma": sigma,
                "five_sigma_limit": limit,
                "kappa_absolute_bound": kappa_bound,
                "Rphase_bound_for_kappa_1_rad_s": (
                    math.inf if abs(args.eta*args.response_factor) == 0
                    else limit / abs(args.eta*args.response_factor)
                )
            })

    output = {
        "schema_version": "atom369-hopf-cms-tabletop-fit-v1",
        "source": {
            "csv": str(Path(args.csv)),
            "value_column": args.value_column,
            "sigma_column": args.sigma_column,
            "q2_column": args.q2_column
        },
        "model_inputs": {
            "eta": args.eta,
            "trial_R_phase_rad_s": args.rphase,
            "explicit_F_CMS": args.response_factor,
            "sigma_multiplier": args.sigma_multiplier,
            "omega0_rad_s": args.omega0_rad_s
        },
        "rows": rows,
        "summary": {
            "min_kappa_absolute_bound": min((r["kappa_absolute_bound"] for r in rows), default=math.inf),
            "max_Rphase_bound_for_kappa_1_rad_s": max(
                (r["Rphase_bound_for_kappa_1_rad_s"] for r in rows), default=math.inf),
            "fit_status": "conditional: response normalization supplied by caller",
            "promotion": False
        }
    }
    print(json.dumps(output, indent=2))

if __name__ == "__main__":
    main()
