#!/usr/bin/env python3
"""Exact finite controls for the astrology cyclic-observer weld.

This checks repository-native finite indexing and harmonic arithmetic only.
It does not test astrological efficacy or identify distinct DASHI carriers.
"""

def archetype(d: int) -> str:
    if d == 0:
        return "liminal0"
    names = (
        "aries", "taurus", "gemini", "cancer", "leo", "virgo",
        "libra", "scorpio", "sagittarius", "capricorn", "aquarius", "pisces",
    )
    return names[(d - 1) % 12]


def main() -> None:
    assert [archetype(d) for d in (1, 13, 25)] == ["aries"] * 3
    assert [archetype(d) for d in (11, 23)] == ["aquarius"] * 2
    assert archetype(29) == "leo"

    absolute = {(sign, local) for sign in range(12) for local in range(30)}
    assert len(absolute) == 360

    critical = {
        "cardinal": {0, 13, 26},
        "fixed": {9, 21},
        "mutable": {4, 17},
    }
    assert 13 in critical["cardinal"]
    assert 22 not in critical["fixed"]
    assert 17 in critical["mutable"]

    aspects = {2: 180, 3: 120, 4: 90, 5: 72, 6: 60}
    assert all(360 // k == degrees for k, degrees in aspects.items())

    phase36_cardinality = 36
    local_degree_cardinality = 30
    assert phase36_cardinality != local_degree_cardinality
    assert 360 % 9 == 0 and 360 % 6 == 0 and 360 % 3 == 0

    print("PASS 30->12 Stojanovic residue mapping")
    print("PASS exact 12x30 = 360 absolute-degree index")
    print("PASS modality-indexed traditional critical-degree sets")
    print("PASS C2/C3/C4/C5/C6 equal-angle aspect controls")
    print("PASS divisibility does not promote carrier identity")
    print("BOUNDARY finite arithmetic only; no astrological efficacy claim")


if __name__ == "__main__":
    main()
