{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiCoefficientContractionExact where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (+_)
open import DASHI.Mathematics.Complexity.PNPBidiCardinalityWaveExact
  using (Phase3; p0; p1; p2; Wave3; wave; zeroWave; characterSum;
         orthogonal0; orthogonal1; orthogonal2)

chargeAdd : Phase3 → Phase3 → Phase3
chargeAdd p0 b = b
chargeAdd p1 p0 = p1
chargeAdd p1 p1 = p2
chargeAdd p1 p2 = p0
chargeAdd p2 p0 = p2
chargeAdd p2 p1 = p0
chargeAdd p2 p2 = p1

compatible : Phase3 → Phase3 → Bool
compatible p0 p0 = true
compatible p0 p1 = false
compatible p0 p2 = false
compatible p1 p0 = false
compatible p1 p1 = false
compatible p1 p2 = true
compatible p2 p0 = false
compatible p2 p1 = true
compatible p2 p2 = false

projected : Bool → Wave3
projected true = wave (+ 3) (+ 0)
projected false = zeroWave

pairProjection : (a b : Phase3) →
  characterSum (chargeAdd a b) ≡ projected (compatible a b)
pairProjection p0 p0 = orthogonal0
pairProjection p0 p1 = orthogonal1
pairProjection p0 p2 = orthogonal2
pairProjection p1 p0 = orthogonal1
pairProjection p1 p1 = orthogonal2
pairProjection p1 p2 = orthogonal0
pairProjection p2 p0 = orthogonal2
pairProjection p2 p1 = orthogonal0
pairProjection p2 p2 = orthogonal1

-- Coefficient degree is an integer-cardinality payload, not a
-- ternary phase coordinate. Charge cancellation does not reduce it.
record GradedCharge : Set where
  constructor graded
  field
    charge : Phase3
    degree : Nat

combine : GradedCharge → GradedCharge → GradedCharge
combine (graded a h) (graded b k) = graded (chargeAdd a b) (h + k)

degreePreserved : (a b : Phase3) (h k : Nat) →
  GradedCharge.degree (combine (graded a h) (graded b k)) ≡ h + k
degreePreserved a b h k = refl

-- Full coefficient convolution, packet compilation and the cost of
-- arbitrary interaction scopes are not discharged by this local law.
