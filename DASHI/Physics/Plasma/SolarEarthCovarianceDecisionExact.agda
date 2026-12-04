module DASHI.Physics.Plasma.SolarEarthCovarianceDecisionExact where

-- All-N ordered receiving decision lift. Reuse the existing exact LDL
-- certificate consumer and finite rational order fold, not another PSD axiom.
-- A supplied decomposition is required on the SAME source coordinates.
-- Transport from an actual complex covariance / continuous field remains
-- an independent obligation; this is the finite rational certificate layer.
open import Agda.Builtin.List using (List)
open import Data.Rational using (ℚ; _≤_; _+_; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; sym)
import Data.Rational.Properties as QP
import DASHI.Physics.YangMills.BalabanRationalLDLCertificate as LDL
open import DASHI.Physics.YangMills.BalabanPhysicalBlockFibreSumsExact using (sumRational)
open import DASHI.Physics.YangMills.BalabanFiniteRationalOrderCoreExact using (sumRationalMonotone)

-- Same source factor coordinates, with arbitrary number of factors.
-- Each factor can itself encode arbitrarily many real/imaginary coordinates.
record QuadraticOrderWitness (Coordinate : Set) : Set₁ where
  field
    lower upper : Coordinate → ℚ
    remainder : List (LDL.LDLTerm Coordinate)
    reconstruct : ∀ x → upper x ≡ lower x + LDL.sumTermValues remainder x

pointwiseOrder :
  ∀ {Coordinate} (w : QuadraticOrderWitness Coordinate) x →
  QuadraticOrderWitness.lower w x ≤ QuadraticOrderWitness.upper w x
pointwiseOrder w x =
  subst (λ z → QuadraticOrderWitness.lower w x ≤ z)
    (sym (QuadraticOrderWitness.reconstruct w x))
    (LDL.baseBelowBasePlusRemainder
      (QuadraticOrderWitness.lower w x)
      (LDL.sumTermValues (QuadraticOrderWitness.remainder w) x)
      (LDL.sumTermValuesNonnegative (QuadraticOrderWitness.remainder w) x))

finiteCovarianceOrder :
  ∀ {Coordinate} (w : QuadraticOrderWitness Coordinate) (factors : List Coordinate) →
  sumRational factors (QuadraticOrderWitness.lower w)
  ≤ sumRational factors (QuadraticOrderWitness.upper w)
finiteCovarianceOrder w factors =
  sumRationalMonotone factors
    (QuadraticOrderWitness.lower w)
    (QuadraticOrderWitness.upper w)
    (pointwiseOrder w)

-- Consume both independently generated residual LDL certificates.
-- The same actual source energy is bracketed; no separate optimizing source.
finiteCovarianceBracket :
  ∀ {Coordinate} (lo hi : QuadraticOrderWitness Coordinate)
    (factors : List Coordinate) →
  (∀ x → QuadraticOrderWitness.upper lo x ≡ QuadraticOrderWitness.lower hi x) →
  sumRational factors (QuadraticOrderWitness.lower lo)
  ≤ sumRational factors (QuadraticOrderWitness.upper hi)
finiteCovarianceBracket lo hi factors common =
  QP.≤-trans (finiteCovarianceOrder lo factors)
    (sumRationalMonotone factors
      (QuadraticOrderWitness.upper lo)
      (QuadraticOrderWitness.upper hi)
      (λ x → subst (λ z → z ≤ QuadraticOrderWitness.upper hi x)
        (sym (common x)) (pointwiseOrder hi x)))


-- Causal superposition is an all-history statement, not independent
-- per-frequency passivity. Each supplied step must own its additive
-- evolution proof on the same fixed material schedule.
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (refl; cong; trans)

module CausalHistory {State Incident : Set}
  (addS : State → State → State)
  (addI : Incident → Incident → Incident) where

  record Step : Set where
    field
      advance : State → Incident → State
      additive : ∀ p q a b →
        advance (addS p q) (addI a b)
        ≡ addS (advance p a) (advance q b)

  record PairedInput : Set where
    field
      dynamics : Step
      left right : Incident

  runLeft : State → List PairedInput → State
  runLeft p [] = p
  runLeft p (s ∷ ss) =
    runLeft (Step.advance (PairedInput.dynamics s) p (PairedInput.left s)) ss

  runRight : State → List PairedInput → State
  runRight p [] = p
  runRight p (s ∷ ss) =
    runRight (Step.advance (PairedInput.dynamics s) p (PairedInput.right s)) ss

  runSum : State → List PairedInput → State
  runSum p [] = p
  runSum p (s ∷ ss) =
    runSum (Step.advance (PairedInput.dynamics s) p
      (addI (PairedInput.left s) (PairedInput.right s))) ss

  historyAdditive : ∀ p q ss →
    runSum (addS p q) ss ≡ addS (runLeft p ss) (runRight q ss)
  historyAdditive p q [] = refl
  historyAdditive p q (s ∷ ss) =
    trans
      (cong (λ x → runSum x ss)
        (Step.additive (PairedInput.dynamics s) p q
          (PairedInput.left s) (PairedInput.right s)))
      (historyAdditive
        (Step.advance (PairedInput.dynamics s) p (PairedInput.left s))
        (Step.advance (PairedInput.dynamics s) q (PairedInput.right s)) ss)

-- Joint terminal condition: two projections of ONE stacked terminal
-- map. This does not prove a numerical kernel basis, rank, or physical
-- restoration of unrepresented material stores.
jointReturn :
  ∀ {History State0 State1 : Set}
  (p0 : History → State0) (p1 : History → State1)
  (zero0 : State0) (zero1 : State1) (y : History) →
  (p0 y , p1 y) ≡ (zero0 , zero1) →
  (p0 y ≡ zero0) × (p1 y ≡ zero1)
jointReturn p0 p1 zero0 zero1 y h =
  cong (λ { (a , b) → a }) h , cong (λ { (a , b) → b }) h

jointReturnStack :
  ∀ {History State0 State1 : Set}
  (p0 : History → State0) (p1 : History → State1)
  (zero0 : State0) (zero1 : State1) (y : History) →
  (p0 y ≡ zero0) × (p1 y ≡ zero1) →
  (p0 y , p1 y) ≡ (zero0 , zero1)
jointReturnStack p0 p1 zero0 zero1 y (refl , refl) = refl
