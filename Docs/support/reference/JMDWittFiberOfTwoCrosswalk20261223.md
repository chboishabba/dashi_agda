# JMD Witt fibre-of-two crosswalk

## Attribution

The motivating observation is from the JMD conversation exported on 23 December
2026. It identifies the distinction between the residue (2=-1) in
(mathbb F_3), the Witt/tower coordinates

\[
2=(2,0,0,\ldots),\qquad 3=(0,1,0,\ldots),\qquad
2\cdot3=(0,2,0,\ldots),
\]

and describes the first-digit fibre of (2) as a self-similar ternary subtree.
This attribution is retained here. The repository does not claim priority for
Witt vectors, Teichmüller lifts, Verschiebung, or CRT.

## Existing owners reused

- `DASHI/Foundations/TriadicFiniteQuotient.agda` owns the finite depth and
  inverse-limit carrier pattern.
- `DASHI/Algebra/TriadicFiniteArithmetic.agda` owns the existing balanced-trit
  carry arithmetic.
- `DASHI/Physics/Closure/ArithmeticCohomologyReceiptSurface.agda` remains a
  target-only receipt and is not promoted into a Witt construction.

## New implementation

`DASHI/Algebra/JMDWittFiberOfTwoExact.agda` supplies the missing narrow bridge:

1. canonical digits `0`, `1`, `2` and finite towers `DigitTower n`;
2. the first-digit fibre constructor and its exact tail characterization;
3. the explicit fibre `2 + 3W` at finite depth;
4. the depth shift `shiftByThree`, with first digit `0`;
5. the exact transition
   `shiftByThree (fiberTwo x) = 0 ∷ 2 ∷ x`;
6. the finite witnesses for `2`, `3`, and `6` at every depth.

## Boundary

This is a canonical finite digit/fibre interface. It does not assert the
universal property of p-typical Witt vectors, analytic \\(\mathbb Z_3\\)
completeness, character-table extrusion, or a global CRT decomposition. Those
remain separate obligations and cannot be inferred from the visualisation or
from the target-only cohomology receipt.

## Result

The JMD geometric intuition is now attached to the existing DASHI tower rather
than left as a dashboard metaphor: the entire fibre is retained as a tail, and
multiplication by (3) is represented by the explicit depth shift that carries
the marked `2` coordinate to the second digit of `6`.
