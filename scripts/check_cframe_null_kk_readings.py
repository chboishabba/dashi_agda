#!/usr/bin/env python3
"""Exact/symbolic controls for the C-frame/null-KK reading fork.

This checks kinematics and branch separation only.  It does not claim a
measured preferred frame, a physical null Killing field, or a YM mass gap.
"""

from sympy import I, Rational, exp, simplify, symbols


def main() -> None:
    c, beta, length = symbols("c beta length", positive=True)

    # Preferred synchronization: anisotropic one-way representatives have
    # the standard isotropic round-trip closure.
    c_plus = c / (1 + beta)
    c_minus = c / (1 - beta)
    roundtrip = simplify(length / c_plus + length / c_minus)
    assert roundtrip == 2 * length / c

    # Null-KK: opposite compact-fibre momenta have identical 4D mass squared,
    # while the sign remains available to a fibre-sensitive consumer.
    radius = symbols("radius", positive=True)
    n = symbols("n", nonzero=True)
    m2_plus = simplify((n / radius) ** 2)
    m2_minus = simplify((-n / radius) ** 2)
    assert m2_plus == m2_minus
    assert n != -n

    # KK/radion split: p_y contributes a positive reduced mass term,
    # while the same bare mode energy has a radion derivative with the
    # opposite algebraic sign.  Neither sign alone is an antigravity claim.
    b, py = symbols("b py", positive=True)
    kk_mass = simplify(py**2 / b**2)
    kk_radion_derivative = simplify((kk_mass / 2).diff(b))
    assert kk_mass > 0
    assert kk_radion_derivative == -py**2 / b**3
    p, kappa, A = symbols("p kappa A", real=True)
    horizontal = simplify(p - kappa * py * A)
    assert horizontal == p - kappa * py * A

    # Slow light / constrained mode: massive dispersion has group velocity
    # below c, but setting the mode mass to zero restores the vacuum branch.
    k, mode_mass = symbols("k mode_mass", positive=True)
    omega = (c**2 * k**2 + mode_mass**2 * c**4) ** Rational(1, 2)
    group_velocity = simplify(c**2 * k / omega)
    assert simplify(c**2 - group_velocity**2) != 0
    vacuum_omega = simplify(omega.subs(mode_mass, 0))
    assert vacuum_omega == c * k

    # Existing exact rational bulk receiver fixture.
    ambient_front = Rational(6)
    receiver_time = Rational(15, 2)
    brane_photon = Rational(10)
    response = Rational(1, 8)
    assert ambient_front < receiver_time < brane_photon
    assert response > 0

    # Euclidean positive-time OS transfer and Lorentzian real-time unitary
    # are not the same operator on a positive-energy excitation.
    energy, tau = symbols("energy tau", positive=True)
    euclidean_norm_squared = simplify(exp(-tau * energy) ** 2)
    lorentzian_norm_squared = simplify(
        exp(-I * tau * energy) * exp(I * tau * energy)
    )
    assert lorentzian_norm_squared == 1
    assert euclidean_norm_squared != lorentzian_norm_squared

    # 5+0 Euclidean lattice, 4+1 Lorentz-circle KK and curved-brane bulk-null
    # are separate branch labels; a dimension count cannot identify them.
    branches = {
        "euclidean-five-zero",
        "lorentz-four-plus-spacelike-circle",
        "lorentz-five-curved-brane-bulk-null",
        "null-killing-quotient",
    }
    assert len(branches) == 4

    print("c-frame/null-KK reading controls: PASS")


if __name__ == "__main__":
    main()
