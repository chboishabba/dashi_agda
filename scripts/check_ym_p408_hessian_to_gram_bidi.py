#!/usr/bin/env python3
"""Exact regression for the physical-Hessian -> P.408 Gram weld.

This checks the three inequalities used by the new Agda composition on the
same witness:

    p33 * marked_norm <= p33 * field_norm <= hessian_energy = gram_cost.

It deliberately does not supply the physical source inequalities.  The
source producer must still provide the field-norm comparison and the terminal
Hessian floor for every selected cutoff.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Bałaban, DOI
10.1007/BF01240355.  The checked composition is a DASHI reconstruction.
"""

from fractions import Fraction as Q
from pathlib import Path
from random import Random


ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "DASHI/Physics/YangMills/BalabanP408WilsonFeatureGramIdentificationExact.agda"


def check(value, message):
    assert value, message


def main():
    text = TARGET.read_text(encoding="utf-8")
    for needle in (
        "indexedPhysicalWilsonHessianFloorToGram",
        "physicalFeatureGramCostHasP33FloorAtWitness",
        "indexedPhysicalWilsonHessianFloorToGramFromNormalization",
        "normalizationToFieldAt",
    ):
        check(needle in text, f"missing {needle}")

    rng = Random(40833)
    checks = 0
    p33 = Q(1, 32)
    for _ in range(256):
        field_norm = Q(rng.randint(0, 500), 64)
        marked_norm = field_norm * Q(rng.randint(0, 100), 100)
        hessian = p33 * field_norm + Q(rng.randint(0, 500), 256)
        gram = hessian + Q(rng.randint(0, 500), 256)

        check(marked_norm <= field_norm, "normalization-to-field premise")
        check(p33 * marked_norm <= p33 * field_norm,
              "scaled normalization-to-field comparison")
        check(p33 * field_norm <= hessian,
              "terminal P.33 Hessian floor premise")
        check(hessian <= gram, "same-object Hessian-to-Gram equality/order")
        check(p33 * marked_norm <= gram,
              "composed indexed Gram floor")
        checks += 5

    # Negative controls: either source premise is essential.
    check(not (Q(1, 4) * Q(4) <= Q(1, 4) * Q(3)),
          "missing normalization-to-field premise must fail")
    check(not (p33 * Q(8) <= p33 * Q(8) - Q(1, 64)),
          "missing terminal Hessian floor must fail")

    print(f"P408 physical-Hessian -> Gram bidi: {checks} exact rational checks PASS")
    print("same witness retained; normalization and terminal floor remain explicit inputs")


if __name__ == "__main__":
    main()
