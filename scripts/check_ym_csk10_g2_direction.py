#!/usr/bin/env python3
"""Audit the existing G2 compiler against the CSK10 forward producer.

The G2 compiler is valuable prior construction, but its certified inequalities
are upper bounds on selected residual/energy quantities.  CSK10 needs a
same-object lower reserve for the effective cost.  This guard records that
direction mismatch instead of allowing a name-level adapter to promote it.
"""

from pathlib import Path


if "__file__" in globals():
    ROOT = Path(__file__).resolve().parents[1]
else:
    ROOT = Path("/content/dashi_agda")
g2 = (ROOT / "DASHI/Physics/YangMills/BalabanLiteralWilsonDegreeOneG2CompilerExact.agda").read_text(encoding="utf-8")
pseudo = (ROOT / "DASHI/Physics/YangMills/BalabanKKTGramPseudoinversePositiveExact.agda").read_text(encoding="utf-8")

assert "rawRelativeSound" in g2
assert "literalWilsonGradientNormRelativeSound" in g2
assert "literalWilsonSelectedMinimizerG2Closes" in g2
assert "≤" in g2
assert "pseudoQuadraticNonnegative" in pseudo
assert "0ℚ ≤ pseudoQuadratic" in pseudo

# The source must not be mistaken for a CSK10 reserve producer merely because
# it mentions Wilson, a Gram pseudoinverse, and a selected minimizer.
assert "CSK10" not in g2
assert "delta * D" not in g2
assert "effectiveCost" not in g2

print("existing G2 direction audit PASS")
print("G2 supplies upper residual/energy control and pseudoinverse nonnegativity")
print("CSK10 lower effective-cost reserve remains a separate same-object input")

