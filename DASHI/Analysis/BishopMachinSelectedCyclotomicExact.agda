module DASHI.Analysis.BishopMachinSelectedCyclotomicExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Classical roots of unity and
-- trigonometric multiple-angle identities; Machin, Bishop/Bridges,
-- Murray/Csimma and original Round11 proof owners retain attribution.
-- Same original configured series; no classical pi or new sign premise.
-- Source-written; exact-head kernel acceptance outstanding.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; _/_)
import Data.Rational.Unnormalised as Q
import Data.Rational.Unnormalised.Properties as QP
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Sum.Base using (inj₂)
open import Data.Nat.Base using (s≤s; z≤n)
open import Relation.Nullary.Decidable.Core using (toWitness)
import Real as R
import RealProperties as RP
import Inverse as I
import DASHI.Analysis.BishopRightDivisionTransportExact as Div
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopImaginaryProductPythagoreanReuseExact as P
import DASHI.Analysis.BishopK04dK05NativeProductDischargeExact as N
import DASHI.Analysis.BishopMachinOriginalCayleyTerminalExact as Terminal
import DASHI.Analysis.BishopMachinPiComplementReflectionFromImaginaryProductExact as Reflection
import DASHI.Analysis.BishopMachinFirstPositiveSineZeroFromNativePhaseExact as First
import DASHI.Foundations.BishopMachinArctanConstructionExact as Machin
import DASHI.Foundations.BishopSineCosineSetoidCongruenceExact as Cong
import DASHI.Foundations.BishopNatSquareRootRegularFloorExact as Root
import DASHI.Foundations.BishopNatSquareRootSemanticSquareExact as Square
import DASHI.Foundations.BishopNatSquareRootPositiveExact as Pos
import DASHI.Foundations.BishopTrigAtZeroExact as Zero
import DASHI.Analysis.BishopMachinTwoPiPeriodFromImaginaryProductExact as Period
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11

open R using (ℝ; _≃_; _<_; _+_; _-_; _*_; 0ℝ; 1ℝ)
pi : ℝ
pi = Machin.bishopMachinPi
angle : ℚᵘ → ℝ
angle q = R._⋆ q * pi

anglePos : ∀ q → 0ℚᵘ Q.< q → 0ℝ < angle q
anglePos q pos = RP.posx⇒0<x (RP.posx,y⇒posx*y
  (RP.0<x⇒posx (RP.p<q⇒p⋆<q⋆ 0ℚᵘ q pos))
  (RP.0<x⇒posx First.sourceMachinPiStrictPositive))

angleBelow : ∀ q → q Q.< 1ℚᵘ → angle q < pi
angleBelow q lt = RP.<-respʳ-≃ (RP.*-identityˡ pi)
  (RP.<-respˡ-≃ (RP.*-comm pi (R._⋆ q))
    (RP.<-respʳ-≃ (RP.*-comm pi 1ℝ)
      (RP.*-monoʳ-<-pos (RP.0<x⇒posx First.sourceMachinPiStrictPositive)
        (RP.p<q⇒p⋆<q⋆ q 1ℚᵘ lt))))

-- Cancellation uses an actual constructive apartness witness, not
-- excluded middle or division through a potentially vanishing sine.
zeroFactor : ∀ x b → 0ℝ < b → x * b ≃ 0ℝ → x ≃ 0ℝ
zeroFactor x b bp eq =
  RP.≃-trans (Div.solveRightMultiplication x b 0ℝ (inj₂ bp) eq)
    (let open RP.ℝ-Solver in
     solve 1 (λ v → Κ 0ℚᵘ ⊗ v ⊜ Κ 0ℚᵘ) RP.≃-refl (I._⁻¹ b (inj₂ bp)))

productPositiveCancels : ∀ x b → 0ℝ < b → 0ℝ < x * b → 0ℝ < x
productPositiveCancels x b bp p =
  RP.<-respʳ-≃ (RP.≃-symm (Div.solveRightMultiplication x b (x * b) (inj₂ bp) RP.≃-refl))
    (RP.posx⇒0<x (RP.posx,y⇒posx*y (RP.0<x⇒posx p)
      (RP.0<x⇒posx (I.0<x⇒0<x⁻¹ (inj₂ bp) bp))))

positiveSum : ∀ a b → 0ℝ < a → 0ℝ < b → 0ℝ < a + b
positiveSum a b ap bp =
  RP.<-trans ap (RP.<-respˡ-≃ (RP.+-identityʳ a) (RP.+-monoˡ-< a bp))

positiveSquareUnique : ∀ a b → 0ℝ < a → 0ℝ < b → a * a ≃ b * b → a ≃ b
positiveSquareUnique a b ap bp eq =
  let
    productZero : (a - b) * (a + b) ≃ 0ℝ
    productZero = RP.≃-trans
      (let open RP.ℝ-Solver in solve 2 (λ a b → (a ⊖ b) ⊗ (a ⊕ b) ⊜ (a ⊗ a) ⊖ (b ⊗ b)) RP.≃-refl a b)
      (RP.≃-trans (RP.+-cong eq RP.≃-refl)
        (let open RP.ℝ-Solver in solve 1 (λ b → b ⊖ b ⊜ Κ 0ℚᵘ) RP.≃-refl (b * b)))
    differenceZero = zeroFactor (a - b) (a + b) (positiveSum a b ap bp) productZero
  in RP.≃-trans
    (let open RP.ℝ-Solver in solve 2 (λ a b → a ⊜ (a ⊖ b) ⊕ b) RP.≃-refl a b)
    (RP.≃-trans (RP.+-cong differenceZero RP.≃-refl) (RP.+-identityˡ b))

module Selected (inputs : Round11.BishopCutset) where
  module Pi = Terminal.NativePi inputs
  s c : ℝ → ℝ
  s = P.sinB inputs
  c = P.cosB inputs
  sinCong = Cong.bishopSinCongruent (Round11.concreteTermIdentification inputs)
  cosCong = Cong.bishopCosCongruent (Round11.concreteTermIdentification inputs)
  unit = N.sourcePythagorean inputs
  sineAdd = λ x y → proj₁ (N.sourceSineCosineAddition inputs x y)
  cosineAdd = λ x y → proj₂ (N.sourceSineCosineAddition inputs x y)
  complement = Reflection.round11SineMachinComplement inputs Pi.product Pi.quarterEqual

  positive : ∀ q → 0ℚᵘ Q.< q → q Q.< 1ℚᵘ → 0ℝ < s (angle q)
  positive q lo hi = Pi.positiveBeforePi (angle q) (anglePos q lo) (angleBelow q hi)

  third : ℝ
  third = angle (+ 1 / 3)
  b3 : ℝ
  b3 = s third
  a3 : ℝ
  a3 = c third
  b3Positive : 0ℝ < b3
  b3Positive = positive (+ 1 / 3) (toWitness {a? = QP._<?_ 0ℚᵘ (+ 1 / 3)} _) (toWitness {a? = QP._<?_ (+ 1 / 3) 1ℚᵘ} _)

  thirdComplement : third + third ≃ Reflection.machinComplement third
  thirdComplement = let open RP.ℝ-Solver in
    solve 1 (λ p → (Κ (+ 1 / 3) ⊗ p) ⊕ (Κ (+ 1 / 3) ⊗ p) ⊜ p ⊖ (Κ (+ 1 / 3) ⊗ p)) RP.≃-refl pi

  thirdDoubleSine : a3 * b3 + b3 * a3 ≃ b3
  thirdDoubleSine = RP.≃-trans (RP.≃-symm (sineAdd third third))
    (RP.≃-trans (sinCong thirdComplement) (complement third))

  thirdCos : a3 ≃ R._⋆ (+ 1 / 2)
  thirdCos =
    let
      z : (a3 - R._⋆ (+ 1 / 2)) * b3 ≃ 0ℝ
      z = RP.≃-trans
        (let open RP.ℝ-Solver in solve 2 (λ a b → (a ⊖ Κ (+ 1 / 2)) ⊗ b ⊜ Κ (+ 1 / 2) ⊗ (((a ⊗ b) ⊕ (b ⊗ a)) ⊖ b)) RP.≃-refl a3 b3)
        (RP.≃-trans (RP.*-cong RP.≃-refl (RP.+-cong thirdDoubleSine RP.≃-refl))
          (let open RP.ℝ-Solver in solve 1 (λ b → Κ (+ 1 / 2) ⊗ (b ⊖ b) ⊜ Κ 0ℚᵘ) RP.≃-refl b3))
      paid = zeroFactor (a3 - R._⋆ (+ 1 / 2)) b3 b3Positive z
    in RP.≃-trans
      (let open RP.ℝ-Solver in solve 1 (λ a → a ⊜ (a ⊖ Κ (+ 1 / 2)) ⊕ Κ (+ 1 / 2)) RP.≃-refl a3)
      (RP.≃-trans (RP.+-cong paid RP.≃-refl) (RP.+-identityˡ (R._⋆ (+ 1 / 2))))

  root3 : ℝ
  root3 = Root.canonicalFloorSquareRootReal 3

  twiceSineSquare : (b3 + b3) * (b3 + b3) ≃ R._⋆ (+ 3 / 1)
  twiceSineSquare =
    let
      eq : R._⋆ (+ 1 / 2) * R._⋆ (+ 1 / 2) + b3 * b3 ≃ 1ℝ
      eq = RP.≃-trans (RP.+-cong (RP.*-cong (RP.≃-symm thirdCos) (RP.≃-symm thirdCos)) RP.≃-refl) (unit third)
    in RP.≃-trans
      (let open RP.ℝ-Solver in solve 1 (λ b → (b ⊕ b) ⊗ (b ⊕ b) ⊜ Κ (+ 4 / 1) ⊗ ((Κ (+ 1 / 2) ⊗ Κ (+ 1 / 2)) ⊕ (b ⊗ b)) ⊖ Κ 1ℚᵘ) RP.≃-refl b3)
      (RP.≃-trans (RP.+-cong (RP.*-cong RP.≃-refl eq) RP.≃-refl)
        (let open RP.ℝ-Solver in solve 0 (Κ (+ 4 / 1) ⊗ Κ 1ℚᵘ ⊖ Κ 1ℚᵘ ⊜ Κ (+ 3 / 1)) RP.≃-refl))

  thirdSine : b3 ≃ R._⋆ (+ 1 / 2) * root3
  thirdSine =
    let e = positiveSquareUnique (b3 + b3) root3
              (positiveSum b3 b3 b3Positive b3Positive)
              (Pos.canonicalFloorSquareRootStrictlyPositive (s≤s z≤n))
              (RP.≃-trans twiceSineSquare (RP.≃-symm (Square.canonicalFloorSquareRootSquaresToNat 3)))
    in RP.≃-trans
      (let open RP.ℝ-Solver in solve 1 (λ b → b ⊜ Κ (+ 1 / 2) ⊗ (b ⊕ b)) RP.≃-refl b3)
      (RP.*-cong RP.≃-refl e)

  -- Actual upper-half-plane omega; complement reflection avoids
  -- a second trigonometric branch argument.
  twoThirdComplement : angle (+ 2 / 3) ≃ Reflection.machinComplement third
  twoThirdComplement = let open RP.ℝ-Solver in
    solve 1 (λ p → Κ (+ 2 / 3) ⊗ p ⊜ p ⊖ (Κ (+ 1 / 3) ⊗ p)) RP.≃-refl pi

  omegaCartesian : C._≈C_
    (C.complex (c (angle (+ 2 / 3))) (s (angle (+ 2 / 3))))
    (C.complex (R.- (R._⋆ (+ 1 / 2))) (R._⋆ (+ 1 / 2) * root3))
  omegaCartesian = C.complex-equivalent
    (RP.≃-trans (cosCong twoThirdComplement)
      (RP.≃-trans (Reflection.round11CosineMachinComplement inputs Pi.product Pi.quarterEqual third)
        (RP.-‿cong thirdCos)))
    (RP.≃-trans (sinCong twoThirdComplement) (RP.≃-trans (complement third) thirdSine))
