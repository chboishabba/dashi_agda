module DASHI.Unified.PrimitiveOrbitPhasePowerExact where

-- Classical cyclic characters and periodic orbit counting; DASHI finite
-- power-action attachment to the existing C3 owner. Not a proof of the
-- full orbit enumeration, analytic zeta, or an absolute arithmetic base.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
import DASHI.Algebra.TriadicDepthOneCharacters as P
open P using (C3Phase; phase0; phase1; phase2; multiplyPhase)

-- The exponent is represented by its residue in C3, not a scalar zero.
power : C3Phase → C3Phase → C3Phase
power phase0 a = phase0
power phase1 a = a
power phase2 a = multiplyPhase a a

multiplyExponent : C3Phase → C3Phase → C3Phase
multiplyExponent phase0 b = phase0
multiplyExponent phase1 b = b
multiplyExponent phase2 phase0 = phase0
multiplyExponent phase2 phase1 = phase2
multiplyExponent phase2 phase2 = phase1

powerComposition : (m n a : C3Phase) →
  power m (power n a) ≡ power (multiplyExponent m n) a
powerComposition phase0 phase0 phase0 = refl
powerComposition phase0 phase0 phase1 = refl
powerComposition phase0 phase0 phase2 = refl
powerComposition phase0 phase1 phase0 = refl
powerComposition phase0 phase1 phase1 = refl
powerComposition phase0 phase1 phase2 = refl
powerComposition phase0 phase2 phase0 = refl
powerComposition phase0 phase2 phase1 = refl
powerComposition phase0 phase2 phase2 = refl
powerComposition phase1 phase0 phase0 = refl
powerComposition phase1 phase0 phase1 = refl
powerComposition phase1 phase0 phase2 = refl
powerComposition phase1 phase1 phase0 = refl
powerComposition phase1 phase1 phase1 = refl
powerComposition phase1 phase1 phase2 = refl
powerComposition phase1 phase2 phase0 = refl
powerComposition phase1 phase2 phase1 = refl
powerComposition phase1 phase2 phase2 = refl
powerComposition phase2 phase0 phase0 = refl
powerComposition phase2 phase0 phase1 = refl
powerComposition phase2 phase0 phase2 = refl
powerComposition phase2 phase1 phase0 = refl
powerComposition phase2 phase1 phase1 = refl
powerComposition phase2 phase1 phase2 = refl
powerComposition phase2 phase2 phase0 = refl
powerComposition phase2 phase2 phase1 = refl
powerComposition phase2 phase2 phase2 = refl

squareReopens : (a : C3Phase) → power phase2 (power phase2 a) ≡ a
squareReopens phase0 = refl
squareReopens phase1 = refl
squareReopens phase2 = refl

cube : C3Phase → C3Phase
cube a = multiplyPhase (multiplyPhase a a) a

cubeIsUnit : (a : C3Phase) → cube a ≡ phase0
cubeIsUnit phase0 = refl
cubeIsUnit phase1 = refl
cubeIsUnit phase2 = refl

-- Wild repetition loses opposite nonzero phases; no decoder of that
-- observed unit alone can recover every original phase.
noCubeDecoder : (decode : C3Phase → C3Phase) →
  ((a : C3Phase) → decode (cube a) ≡ a) → ⊥
noCubeDecoder decode law = distinct (join (reverse (law phase1)) (law phase2))
  where
    reverse : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
    reverse refl = refl
    join : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
    join refl q = q
    distinct : phase1 ≡ phase2 → ⊥
    distinct ()

