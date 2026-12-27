#!/usr/bin/env python3
"""Symbolic harmonic-Wannier certificate for the Atom369 S1 -> 27 surface.

This certifies the normalized Gaussian tight-binding approximation on a
three-well circle. It does not claim that exact Mathieu integrals or domain
closure have been solved.
"""
from __future__ import annotations
import argparse
import json
import sympy as sp

def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--eta", type=sp.Rational, required=True)
    p.add_argument("--phi-m", type=sp.Rational, default=sp.Rational("0.0051904017028161055"))
    p.add_argument("--omega0-rad-s", type=sp.Rational,
                   default=sp.Rational("57759008871.57627"))
    p.add_argument("--c-m-s", type=sp.Rational, default=sp.Rational("299792458"))
    args = p.parse_args()

    eta = args.eta
    phi = args.phi_m
    omega0 = args.omega0_rad_s
    c = args.c_m_s
    V0 = eta * omega0**2
    sigma = (2*c**2/(9*phi**2*V0))**sp.Rational(1, 4)
    d = 2*sp.pi/3
    overlap = sp.exp(-d**2/(4*sigma**2))
    kinetic_matrix = overlap*(1/(2*sigma**2) - d**2/(4*sigma**4))
    t_hop_gaussian = (c**2/phi**2) * sp.Abs(kinetic_matrix)
    delta_369_gaussian = 3*t_hop_gaussian

    output = {
        "schema_version": "atom369-hopf-wannier-certificate-v1",
        "inputs": {"eta": str(eta), "phi_m": str(phi),
                   "omega0_rad_s": str(omega0), "c_m_s": str(c)},
        "certificate": {
            "coordinate": "theta on S1(Phi), three minima separated by 2*pi/3",
            "basis": "normalized harmonic Gaussian Wannier orbitals",
            "sigma_theta_exact": str(sp.simplify(sigma)),
            "nearest_neighbour_separation_exact": str(d),
            "overlap_exact": str(sp.simplify(overlap)),
            "kinetic_matrix_element_exact": str(sp.simplify(kinetic_matrix)),
            "t_hop_gaussian_exact": str(sp.simplify(t_hop_gaussian)),
            "delta_omega_369_gaussian_exact": str(sp.simplify(delta_369_gaussian)),
            "overlap_numeric": float(overlap.evalf()),
            "t_hop_numeric_rad_s": float(t_hop_gaussian.evalf()),
            "delta_omega_369_numeric_rad_s": float(delta_369_gaussian.evalf())
        },
        "status": {
            "gaussian_normalization": "closed",
            "periodic_boundary_identification": "assumed",
            "self_adjoint_domain": "conditional on periodic H2 domain",
            "exact_mathieu_wannier_integrals": "remaining",
            "exact_projected_equality": "remaining",
            "promotion": False
        }
    }
    print(json.dumps(output, indent=2))

if __name__ == "__main__":
    main()
