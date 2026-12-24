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

- `DASHI/Cognition/RecursiveFibreTower.agda` owns the recursive phase fibre,
  projection, inverse-limit shape, and ternary tetration recurrence.
- `DASHI/Cognition/Base369ZeroFibre.agda` owns the existing 3/6/9 common-base
  fibre and balanced-trit projection.
- `DASHI/Cognition/PhaseEnrichedTrit.agda` owns the finite three-phase hidden
  coordinate above the observed trit.
- The underlying finite quotient/carry owners remain `TriadicFiniteQuotient`
  and `TriadicFiniteArithmetic`; they are not duplicated here.
- `DASHI/Physics/Closure/ArithmeticCohomologyReceiptSurface.agda` remains a
  target-only receipt and is not promoted into a Witt construction.

## New implementation

`DASHI/Algebra/JMDWittShtukaFibrePullbackExact.agda` supplies the missing integrated bridge and is attached to `DASHI/EverythingTOESymmetryResolved369.agda`:

1. the existing `BT.neg`/`Base369.tri-high` interpretation of residue `2`;
2. the existing `RecursivePhaseFibre` as the full observed fibre carrier;
3. `pullTwoFibre`, which retains the hidden `Phase3` coordinate;
4. exact projection and fibre-preservation proofs;
5. the three explicit second-coordinate branches;
6. the all-depth `twoFibrePath`, linked to the existing ternary tetration owner.

The finite digit/shift portion is now explicit in the same consumer:

- `TwoDigitAddress` and `phaseAddress` expose `(2, phase)` without claiming a
  universal Witt coordinate model;
- `shiftByThree` is the finite base-shift chart;
- `twoShiftIsSix` and `sixAddressIsZeroTwo` prove the concrete `(2,0)` to
  `(0,2)` transition;
- `phaseAddressShift` proves that every retained phase branch has the same
  shifted marked address while the recursive fibre keeps its tail.

This is the finite fibre/shift weld. It is intentionally not a claim that the
existing `RecursivePhaseFibre` is definitionally the full ring `W(F_3)`.

## Boundary

This is an integrated finite fibre/pullback consumer over the repository's existing carriers. It does not assert the
universal property of p-typical Witt vectors, analytic \\(\mathbb Z_3\\)
completeness, character-table extrusion, or a global CRT decomposition. Those
remain separate obligations and cannot be inferred from the visualisation or
from the target-only cohomology receipt.

## Result

The JMD geometric intuition is now attached to the existing DASHI tower rather
than left as a dashboard metaphor: the entire fibre is retained as a tail, and
multiplication by (3) is represented by the explicit depth shift that carries
the marked `2` coordinate to the second digit of `6`.
