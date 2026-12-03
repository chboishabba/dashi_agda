module DASHI.Algebra.Quantum.ShorReducedMonicPowerReceiptExact where

-- Literal total power/phase producer for a SUPPLIED monic modulus.
-- No claim that every cyclotomic build succeeds or that the supplied
-- root is primitive. This reuses the actual Cut46 Maybe API.
open import DASHI.Core.Prelude
open import Data.List.Base using (length)
open import Data.Maybe.Base using (just)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as RP
open import Relation.Nullary using (yes; no)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicDivisionProofExact using (trimLength)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicCanonicalCarrierExact

canonicalHead : ∀ a as → Canonical (a ∷ as) → ¬ (a ≡ 0ℚ)
canonicalHead a as ca az with RP._≟_ a 0ℚ
... | no ne = ne az
... | yes _ = impossible (subst (λ n → n ≤ length as) (cong length ca) (trimLength as))
  where
    impossible : suc (length as) ≤ length as → ⊥
    impossible h = <⇒≱ (s≤s (≤-refl {n = length as})) h

module Power (ps : Poly) where
  module C = ReducedMonic ps
  module A = Arithmetic C.p

  powerR : C.Reduced → Nat → C.Reduced
  powerR z zero = C.oneR
  powerR z (suc n) = C.mulR (powerR z n) z

  powerExact : ∀ z n →
    A.power (C.coefficients z) n ≡ just (C.coefficients (powerR z n))
  powerExact z zero = C.reduceExact A.oneP
  powerExact z (suc n) rewrite powerExact z n = C.mulExact (powerR z n) z

  rootExact : A.root ≡ just (C.coefficients C.rootR)
  rootExact = C.reduceExact (1ℚ ∷ 0ℚ ∷ [])

  rootPowerR : Nat → C.Reduced
  rootPowerR n = powerR C.rootR n

  rootPowerExact : ∀ n →
    A.rootPower n ≡ just (C.coefficients (rootPowerR n))
  rootPowerExact n rewrite rootExact = powerExact C.rootR n

  phaseR : Nat → Nat → C.Reduced
  phaseR i j = rootPowerR (i * j)

  phaseExact : ∀ i j →
    A.phase i j ≡ just (C.coefficients (phaseR i j))
  phaseExact i j = rootPowerExact (i * j)

  powerCanonical : ∀ z n → Canonical (C.coefficients (powerR z n))
  powerCanonical z n = C.canonical (powerR z n)

  powerBounded : ∀ z n → length (C.coefficients (powerR z n)) < length C.p
  powerBounded z n = C.bounded (powerR z n)

  phaseBounded : ∀ i j → length (C.coefficients (phaseR i j)) < length C.p
  phaseBounded i j = powerBounded C.rootR (i * j)

  -- A successful original cyclotomic construction can use this module
  -- once its returned list is proved monic. No change to build or its
  -- explicit refusal behavior is made.
