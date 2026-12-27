#!/usr/bin/env python3
"""Ordinary-MHD regression for the Atom369 FRC candidate channel."""
from __future__ import annotations
import json
import subprocess
import sys

def main() -> int:
    out = subprocess.check_output(
        [sys.executable, "scripts/atom369_hopf_frc_sweep.py",
         "--r-phase-s-1", "0", "1e-6",
         "--drive-s-1", "1", "--collision-s-1", "1"],
        text=True)
    result = json.loads(out)
    rows = result["rows"]
    assert rows[0]["ordinary_limit_exact_input"] is True
    assert rows[0]["candidate_phase_force_density_N_m3"] == 0.0
    assert rows[1]["candidate_phase_force_density_N_m3"] > 0.0
    assert all(row["promotion"] is False for row in rows)
    print(json.dumps({
        "schema": "Atom369HopfFRCMHDRegressionReceipt",
        "ordinary_limit": "PASS: R_phase=0 produces zero candidate phase channel",
        "candidate_channel": "PASS: nonzero R_phase remains explicitly conditional",
        "promotion": False
    }, indent=2))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
