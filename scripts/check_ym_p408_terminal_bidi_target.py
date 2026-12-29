#!/usr/bin/env python3
"""Regression checks for the P408/P33 terminal BIDI target.

The terminal floor is a single P.33 coefficient times the physical
norm-square.  This is the same quantity used by the physical Hessian premise;
an accidental second norm factor would no longer be a same-object transport.
"""

from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "DASHI/Physics/YangMills/BalabanP408WilsonTerminalHessianBidiExact.agda"


def between(text: str, start: str, end: str) -> str:
    left = text.index(start)
    right = text.index(end, left)
    return text[left:right]


def main() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    premise = between(text, "physicalP33FloorAtWitness :", "-- This is the terminal-consumer identification")
    backward = between(text, "terminalHessianBackwardEdge :", "terminalHessianBackwardEdge data =")
    assert premise.count("physicalSU2BondNormSq") == 1
    assert backward.count("physicalSU2BondNormSq") == 1, backward
    assert "* Coordinates.physicalSU2BondNormSq (literalField data)\n    *" not in backward
    assert "terminalHessianForwardEdge" in text
    assert "terminalHessianBidiWeld" in text

    # The selected-tangent constructor owns the square canonically from its
    # physical calibration.  It must not refer to a discarded/undeclared
    # external square premise.
    selected_input = between(
        text,
        "record SelectedP408WilsonTangentInput",
        "open SelectedP408WilsonTangentInput public",
    )
    selected_constructor = between(
        text,
        "selectedP408WilsonTangentToTerminalBidi data = record",
        "selectedP408WilsonTangentBidiLevel",
    )
    assert "squareCalibrationIsPhysical" not in selected_input
    assert "terminalSquareFromBackground" in selected_constructor
    assert "; squareCalibrationIsPhysical = refl" in selected_constructor
    assert "squareCalibrationIsPhysical data" not in selected_constructor
    print("P408/P33 terminal BIDI target: PASS")
    print("single physical norm-square retained on premise and backward edge")
    print("selected tangent square: canonical physical calibration")


if __name__ == "__main__":
    main()
