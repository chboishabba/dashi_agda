#!/usr/bin/env python3
"""Exact finite regression for the astrological cyclic-observer weld.

External numeric calibration:
NASA/JPL Solar System Dynamics, Planetary Physical Parameters
https://ssd.jpl.nasa.gov/planets/phys_par.html

The decimal sidereal orbital periods are treated as exact decimal source
literals for this regression. This checks finite arithmetic and observer-grid
relationships only. It does not claim astrological causation or prediction.
"""
from fractions import Fraction


def q(decimal_text: str) -> Fraction:
    whole, frac = decimal_text.split(".")
    sign = -1 if whole.startswith("-") else 1
    digits = whole.lstrip("-") + frac
    return sign * Fraction(int(digits), 10 ** len(frac))


JPL_YEARS = {
    "Mercury": q("0.2408467"),
    "Venus": q("0.61519726"),
    "Earth": q("1.0000174"),
    "Mars": q("1.8808476"),
    "Jupiter": q("11.862615"),
    "Saturn": q("29.447498"),
    "Uranus": q("84.016846"),
    "Neptune": q("164.79132"),
}


def synodic(a: Fraction, b: Fraction) -> Fraction:
    return 1 / abs(1 / a - 1 / b)


def degree_archetype(d: int) -> int | None:
    assert 0 <= d < 30
    return None if d == 0 else 1 + ((d - 1) % 12)


def main() -> None:
    assert 12 * 30 == 360
    assert 36 * 10 == 360
    assert 5 * 72 == 360
    assert 6 * 60 == 360
    assert 4 * 90 == 360
    assert 3 * 120 == 360
    assert 2 * 180 == 360

    assert [degree_archetype(d) for d in (1, 13, 25)] == [1, 1, 1]
    assert [degree_archetype(d) for d in (11, 23)] == [11, 11]
    assert degree_archetype(29) == 5
    assert degree_archetype(0) is None

    critical = {
        "cardinal": {0, 13, 26},
        "fixed": {9, 21},
        "mutable": {4, 17},
    }
    assert 13 in critical["cardinal"]
    assert 22 not in critical["fixed"]
    assert 17 in critical["mutable"]

    tv, te = JPL_YEARS["Venus"], JPL_YEARS["Earth"]
    sve = synodic(tv, te)
    five_synodic = 5 * sve
    eight_earth = 8 * te
    relative_error = abs(five_synodic - eight_earth) / eight_earth

    assert relative_error < Fraction(1, 1000)
    assert five_synodic != eight_earth

    resonance_error = abs(8 * te - 13 * tv) / (8 * te)
    assert resonance_error < Fraction(1, 1000)
    assert 8 * te != 13 * tv

    print("PASS existing 360 grid refines C2/C3/C4/C5/C6/Phase36/sign-degree grids")
    print("PASS 30->12 degree-theory residue mapping with zero kept separate")
    print("PASS modality-indexed traditional critical-degree controls")
    print(f"PASS JPL Venus-Earth synodic years = {float(sve):.9f}")
    print(f"PASS 5 synodic vs 8 Earth relative mismatch = {float(relative_error):.9%}")
    print(f"PASS 13 Venus vs 8 Earth relative mismatch = {float(resonance_error):.9%}")
    print("BOUNDARY fivefold recurrence is a near resonance, not exact physical periodicity")
    print("BOUNDARY no astrological semantic efficacy inferred from orbital arithmetic")


if __name__ == "__main__":
    main()
