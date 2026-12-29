#!/usr/bin/env python3
"""Gaussian and periodic-Mathieu certificates for the Atom369 S1 -> 27 surface.

The Mathieu lane evaluates exact characteristic values and periodic Mathieu
functions when SciPy is installed. It is a spectral benchmark and bound
surface; it does not silently turn band-edge values into a 27-state
intertwiner.
"""
from __future__ import annotations
import argparse
import json
import sympy as sp

def gaussian_certificate(eta, phi, omega0, c):
    V0 = eta * omega0**2
    sigma = (2*c**2/(9*phi**2*V0))**sp.Rational(1, 4)
    d = 2*sp.pi/3
    overlap = sp.exp(-d**2/(4*sigma**2))
    kinetic = overlap*(1/(2*sigma**2) - d**2/(4*sigma**4))
    hopping = (c**2/phi**2) * sp.Abs(kinetic)
    return {
        "sigma_theta_exact": str(sp.simplify(sigma)),
        "nearest_neighbour_separation_exact": str(d),
        "overlap_exact": str(sp.simplify(overlap)),
        "kinetic_matrix_element_exact": str(sp.simplify(kinetic)),
        "t_hop_gaussian_exact": str(sp.simplify(hopping)),
        "delta_omega_369_gaussian_exact": str(sp.simplify(3*hopping)),
        "overlap_numeric": float(overlap.evalf()),
        "t_hop_numeric_rad_s": float(hopping.evalf()),
        "delta_omega_369_numeric_rad_s": float((3*hopping).evalf())
    }

def mathieu_certificate(eta, phi, omega0, c):
    try:
        from scipy.integrate import quad
        from scipy.special import mathieu_a, mathieu_b, mathieu_cem
    except ImportError:
        return {"status": "unavailable: scipy is required", "promotion": False}

    # x = 3 theta / 2 gives cos(3 theta) = cos(2 x).
    # Standard Mathieu: -y'' + 2 q cos(2x)y = a y.
    K = float((c/phi)**2)
    q = float(-2 * eta * omega0**2 / (9 * K))
    a0 = float(mathieu_a(0, q))
    b1 = float(mathieu_b(1, q))
    a1 = float(mathieu_a(1, q))
    scale = 9*K/4
    V0 = float(eta * omega0**2)
    energies = {
        "a0_periodic": V0 + scale*a0,
        "b1_antiperiodic": V0 + scale*b1,
        "a1_periodic": V0 + scale*a1
    }
    def norm_cem(m):
        val = quad(lambda x: float(mathieu_cem(m, q, x))**2, 0.0, 2*sp.pi, limit=400)[0]
        return val**0.5
    norms = {"cem0_norm_on_2pi": norm_cem(0), "cem1_norm_on_2pi": norm_cem(1)}
    ordered = sorted(energies.items(), key=lambda item: item[1])
    gap = ordered[1][1] - ordered[0][1]
    return {
        "status": "computed",
        "coordinate_change": "x = 3 theta / 2",
        "mathieu_q": q,
        "characteristic_values": {"a0": a0, "b1": b1, "a1": a1},
        "energy_band_edges_rad_s2": energies,
        "lowest_edge_gap_rad_s2": gap,
        "periodic_function_norms_on_x_0_2pi": norms,
        "interpretation": "exact Mathieu band-edge certificate; three-cell Floquet sampling and 27-state equality remain",
        "promotion": False
    }

def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--eta", type=sp.Rational, required=True)
    p.add_argument("--phi-m", type=sp.Rational, default=sp.Rational("0.0051904017028161055"))
    p.add_argument("--omega0-rad-s", type=sp.Rational, default=sp.Rational("57759008871.57627"))
    p.add_argument("--c-m-s", type=sp.Rational, default=sp.Rational("299792458"))
    args = p.parse_args()
    gaussian = gaussian_certificate(args.eta, args.phi_m, args.omega0_rad_s, args.c_m_s)
    mathieu = mathieu_certificate(args.eta, args.phi_m, args.omega0_rad_s, args.c_m_s)
    output = {
        "schema_version": "atom369-hopf-wannier-certificate-v2",
        "inputs": {"eta": str(args.eta), "phi_m": str(args.phi_m),
                   "omega0_rad_s": str(args.omega0_rad_s), "c_m_s": str(args.c_m_s)},
        "gaussian_certificate": gaussian,
        "mathieu_certificate": mathieu,
        "status": {
            "gaussian_normalization": "closed",
            "mathieu_characteristic_values": mathieu.get("status"),
            "periodic_boundary_identification": "explicit in the circle coordinate, but domain proof remains",
            "self_adjoint_domain": "conditional on periodic H2 domain",
            "exact_projected_equality": "remaining",
            "promotion": False
        }
    }
    print(json.dumps(output, indent=2))

if __name__ == "__main__":
    main()
