module DASHI.Analysis.BishopMachinPrimitiveThirtyPhaseExact where

-- Johl Brown / DASHI: the literal original Machin pi supplies the
-- primitive 30th phase on the original signed-factorial complex carrier.
-- Machin and classical roots of unity retain attribution.
-- Source-written; kernel acceptance remains separate.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; _/_; _<_)
import Data.Rational.Unnormalised as U
import Data.Rational.Unnormalised.Properties as QP
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Data.Empty using (⊥)
import Data.Fin.Base as Fin
open import Data.Product.Base using (proj₁; proj₂)
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopMachinTwoPointCayleyCompositionExact as Two
import DASHI.Analysis.BishopMachinOriginalCayleyTerminalExact as Terminal
import DASHI.Analysis.BishopMachinFirstPositiveSineZeroFromNativePhaseExact as First
import DASHI.Analysis.BishopImaginaryProductPythagoreanReuseExact as Product
import DASHI.Analysis.BishopMachinTwoPiPeriodFromImaginaryProductExact as Period
import DASHI.Foundations.BishopMachinArctanConstructionExact as Machin
import DASHI.Foundations.BishopTrigAtZeroExact as Origin
import DASHI.Foundations.BishopExponentialPositiveOrderExact as ExpZero
import DASHI.Moonshine.BishopMachinSetoidComplexInstanceExact as Route
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11

piB : R.ℝ
piB = Machin.bishopMachinPi

fractionAngle : ℚᵘ → R.ℝ
fractionAngle q = R._*_ (R._⋆ q) piB

angle : Nat → R.ℝ
angle n = fractionAngle (+ n / 15)

piPositive : R._<_ R.0ℝ piB
piPositive = First.sourceMachinPiStrictPositive

fractionPositive : ∀ q → 0ℚᵘ < q → R._<_ R.0ℝ (fractionAngle q)
fractionPositive q p =
  RP.<-respˡ-≃ (RP.*-zeroˡ piB)
    (RP.*-monoʳ-<-pos (RP.0<x⇒posx piPositive) (RP.p<q⇒p⋆<q⋆ 0ℚᵘ q p))

fractionBelowPi : ∀ q → q < 1ℚᵘ → R._<_ (fractionAngle q) piB
fractionBelowPi q p =
  RP.<-respʳ-≃ (RP.*-identityˡ piB)
    (RP.*-monoʳ-<-pos (RP.0<x⇒posx piPositive) (RP.p<q⇒p⋆<q⋆ q 1ℚᵘ p))

module Native (inputs : Round11.BishopCutset) where
  module Endpoint = Terminal.NativePi inputs

  phase : R.ℝ → C.BishopComplex
  phase = Two.expImag inputs

  zeta : C.BishopComplex
  zeta = phase (angle 1)

  trigPair : R.ℝ → C.BishopComplex
  trigPair x = C.complex (Product.cosB inputs x) (Product.sinB inputs x)

  phaseRead : ∀ x → C._≈C_ (phase x) (trigPair x)
  phaseRead x = C.complex-equivalent
    (RP.≃-trans (RP.*-cong ExpZero.bishopExpZero RP.≃-refl)
      (RP.*-identityˡ (Product.cosB inputs x)))
    (RP.≃-trans (RP.*-cong ExpZero.bishopExpZero RP.≃-refl)
      (RP.*-identityˡ (Product.sinB inputs x)))

  phaseCong : ∀ {x y} → R._≃_ x y → C._≈C_ (phase x) (phase y)
  phaseCong p = C.expCongruent (Route.machinTranscendentals inputs)
    (C.complex-equivalent RP.≃-refl p)

  phaseZero : C._≈C_ (phase R.0ℝ) C.oneC
  phaseZero = C.≈C-trans (phaseRead R.0ℝ)
    (C.complex-equivalent (Origin.round11CosineAtZero inputs) (Origin.round11SineAtZero inputs))

  phasePi : C._≈C_ (phase piB) (C.negC C.oneC)
  phasePi = C.≈C-trans (phaseRead piB)
    (C.complex-equivalent
      (proj₂ (Product.round11MachinTrigEndpointFromImaginaryProduct inputs Endpoint.product Endpoint.quarterEqual))
      (RP.≃-trans
        (proj₁ (Product.round11MachinTrigEndpointFromImaginaryProduct inputs Endpoint.product Endpoint.quarterEqual))
        (RP.≃-symm RP.0≃-0)))

  phaseTwoPi : C._≈C_ (phase Period.twoMachinPi) C.oneC
  phaseTwoPi = C.≈C-trans (phaseRead Period.twoMachinPi)
    (C.complex-equivalent
      (Period.round11CosineAtTwoPi inputs Endpoint.product Endpoint.quarterEqual)
      (Period.round11SineAtTwoPi inputs Endpoint.product Endpoint.quarterEqual))

  powerStep : ∀ n → R._≃_ (angle (suc n)) (R._+_ (angle 1) (angle n)) →
    C._≈C_ (C.powC zeta n) (phase (angle n)) →
    C._≈C_ (C.powC zeta (suc n)) (phase (angle (suc n)))
  powerStep n step previous =
    C.≈C-trans (C.mulCongruent (C.≈C-refl zeta) previous)
      (C.≈C-sym (C.≈C-trans (phaseCong step)
        (Endpoint.product (angle 1) (angle n))))

  power0 : C._≈C_ (C.powC zeta 0) (phase (angle 0))
  power0 = C.≈C-sym (C.≈C-trans (phaseCong
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 0 / 15) ⊗ p) ⊜ Κ 0ℚᵘ) RP.≃-refl piB)) phaseZero)

  power1 : C._≈C_ (C.powC zeta 1) (phase (angle 1))
  power1 = powerStep 0
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 1 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 0 / 15) ⊗ p)))
        RP.≃-refl piB)
    power0

  power2 : C._≈C_ (C.powC zeta 2) (phase (angle 2))
  power2 = powerStep 1
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 2 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 1 / 15) ⊗ p)))
        RP.≃-refl piB)
    power1

  power3 : C._≈C_ (C.powC zeta 3) (phase (angle 3))
  power3 = powerStep 2
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 3 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 2 / 15) ⊗ p)))
        RP.≃-refl piB)
    power2

  power4 : C._≈C_ (C.powC zeta 4) (phase (angle 4))
  power4 = powerStep 3
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 4 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 3 / 15) ⊗ p)))
        RP.≃-refl piB)
    power3

  power5 : C._≈C_ (C.powC zeta 5) (phase (angle 5))
  power5 = powerStep 4
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 5 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 4 / 15) ⊗ p)))
        RP.≃-refl piB)
    power4

  power6 : C._≈C_ (C.powC zeta 6) (phase (angle 6))
  power6 = powerStep 5
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 6 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 5 / 15) ⊗ p)))
        RP.≃-refl piB)
    power5

  power7 : C._≈C_ (C.powC zeta 7) (phase (angle 7))
  power7 = powerStep 6
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 7 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 6 / 15) ⊗ p)))
        RP.≃-refl piB)
    power6

  power8 : C._≈C_ (C.powC zeta 8) (phase (angle 8))
  power8 = powerStep 7
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 8 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 7 / 15) ⊗ p)))
        RP.≃-refl piB)
    power7

  power9 : C._≈C_ (C.powC zeta 9) (phase (angle 9))
  power9 = powerStep 8
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 9 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 8 / 15) ⊗ p)))
        RP.≃-refl piB)
    power8

  power10 : C._≈C_ (C.powC zeta 10) (phase (angle 10))
  power10 = powerStep 9
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 10 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 9 / 15) ⊗ p)))
        RP.≃-refl piB)
    power9

  power11 : C._≈C_ (C.powC zeta 11) (phase (angle 11))
  power11 = powerStep 10
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 11 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 10 / 15) ⊗ p)))
        RP.≃-refl piB)
    power10

  power12 : C._≈C_ (C.powC zeta 12) (phase (angle 12))
  power12 = powerStep 11
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 12 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 11 / 15) ⊗ p)))
        RP.≃-refl piB)
    power11

  power13 : C._≈C_ (C.powC zeta 13) (phase (angle 13))
  power13 = powerStep 12
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 13 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 12 / 15) ⊗ p)))
        RP.≃-refl piB)
    power12

  power14 : C._≈C_ (C.powC zeta 14) (phase (angle 14))
  power14 = powerStep 13
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 14 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 13 / 15) ⊗ p)))
        RP.≃-refl piB)
    power13

  power15 : C._≈C_ (C.powC zeta 15) (phase (angle 15))
  power15 = powerStep 14
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 15 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 14 / 15) ⊗ p)))
        RP.≃-refl piB)
    power14

  power16 : C._≈C_ (C.powC zeta 16) (phase (angle 16))
  power16 = powerStep 15
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 16 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 15 / 15) ⊗ p)))
        RP.≃-refl piB)
    power15

  power17 : C._≈C_ (C.powC zeta 17) (phase (angle 17))
  power17 = powerStep 16
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 17 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 16 / 15) ⊗ p)))
        RP.≃-refl piB)
    power16

  power18 : C._≈C_ (C.powC zeta 18) (phase (angle 18))
  power18 = powerStep 17
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 18 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 17 / 15) ⊗ p)))
        RP.≃-refl piB)
    power17

  power19 : C._≈C_ (C.powC zeta 19) (phase (angle 19))
  power19 = powerStep 18
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 19 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 18 / 15) ⊗ p)))
        RP.≃-refl piB)
    power18

  power20 : C._≈C_ (C.powC zeta 20) (phase (angle 20))
  power20 = powerStep 19
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 20 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 19 / 15) ⊗ p)))
        RP.≃-refl piB)
    power19

  power21 : C._≈C_ (C.powC zeta 21) (phase (angle 21))
  power21 = powerStep 20
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 21 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 20 / 15) ⊗ p)))
        RP.≃-refl piB)
    power20

  power22 : C._≈C_ (C.powC zeta 22) (phase (angle 22))
  power22 = powerStep 21
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 22 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 21 / 15) ⊗ p)))
        RP.≃-refl piB)
    power21

  power23 : C._≈C_ (C.powC zeta 23) (phase (angle 23))
  power23 = powerStep 22
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 23 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 22 / 15) ⊗ p)))
        RP.≃-refl piB)
    power22

  power24 : C._≈C_ (C.powC zeta 24) (phase (angle 24))
  power24 = powerStep 23
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 24 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 23 / 15) ⊗ p)))
        RP.≃-refl piB)
    power23

  power25 : C._≈C_ (C.powC zeta 25) (phase (angle 25))
  power25 = powerStep 24
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 25 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 24 / 15) ⊗ p)))
        RP.≃-refl piB)
    power24

  power26 : C._≈C_ (C.powC zeta 26) (phase (angle 26))
  power26 = powerStep 25
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 26 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 25 / 15) ⊗ p)))
        RP.≃-refl piB)
    power25

  power27 : C._≈C_ (C.powC zeta 27) (phase (angle 27))
  power27 = powerStep 26
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 27 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 26 / 15) ⊗ p)))
        RP.≃-refl piB)
    power26

  power28 : C._≈C_ (C.powC zeta 28) (phase (angle 28))
  power28 = powerStep 27
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 28 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 27 / 15) ⊗ p)))
        RP.≃-refl piB)
    power27

  power29 : C._≈C_ (C.powC zeta 29) (phase (angle 29))
  power29 = powerStep 28
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 29 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 28 / 15) ⊗ p)))
        RP.≃-refl piB)
    power28

  power30 : C._≈C_ (C.powC zeta 30) (phase (angle 30))
  power30 = powerStep 29
    (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 30 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ (Κ (+ 29 / 15) ⊗ p)))
        RP.≃-refl piB)
    power29

  orderThirty : C._≈C_ (C.powC zeta 30) C.oneC
  orderThirty = C.≈C-trans power30
    (C.≈C-trans (phaseCong (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 30 / 15) ⊗ p) ⊜ (p ⊕ p)) RP.≃-refl piB))
      phaseTwoPi)

  halfOrder : C._≈C_ (C.powC zeta 15) (C.negC C.oneC)
  halfOrder = C.≈C-trans power15
    (C.≈C-trans (phaseCong (let open RP.ℝ-Solver in
      solve 1 (λ p → (Κ (+ 15 / 15) ⊗ p) ⊜ p) RP.≃-refl piB))
      phasePi)

  interiorSinePositive : ∀ q → 0ℚᵘ < q → q < 1ℚᵘ →
    R._<_ R.0ℝ (Product.sinB inputs (fractionAngle q))
  interiorSinePositive q p b =
    Endpoint.positiveBeforePi (fractionAngle q) (fractionPositive q p) (fractionBelowPi q b)

  powerPositiveImag : ∀ n → C._≈C_ (C.powC zeta n) (phase (angle n)) →
    0ℚᵘ < (+ n / 15) → (+ n / 15) < 1ℚᵘ →
    R._<_ R.0ℝ (C.im (C.powC zeta n))
  powerPositiveImag n read p b =
    RP.<-respʳ-≃ (RP.≃-symm (C.imEquivalent (C.≈C-trans read (phaseRead (angle n)))))
      (interiorSinePositive (+ n / 15) p b)

  nontrivialPositive : ∀ n → R._<_ R.0ℝ (C.im (C.powC zeta n)) →
    C._≈C_ (C.powC zeta n) C.oneC → ⊥
  nontrivialPositive n p eq = RP.<-irrefl (RP.≃-symm (C.imEquivalent eq)) p

  nontrivialNegative : ∀ n → R._<_ (C.im (C.powC zeta n)) R.0ℝ →
    C._≈C_ (C.powC zeta n) C.oneC → ⊥
  nontrivialNegative n p eq = RP.<-irrefl (C.imEquivalent eq) p

  -- The other half of the period is the exact native pi-shift.
  powerNegativeImag : ∀ n k → C._≈C_ (C.powC zeta n) (phase (angle n)) →
    R._≃_ (angle n) (R._+_ (angle k) piB) →
    0ℚᵘ < (+ k / 15) → (+ k / 15) < 1ℚᵘ →
    R._<_ (C.im (C.powC zeta n)) R.0ℝ
  powerNegativeImag n k read shift p b =
    RP.<-respˡ-≃
      (RP.≃-symm (RP.≃-trans
        (C.imEquivalent (C.≈C-trans read
          (C.≈C-trans (phaseCong shift) (phaseRead (R._+_ (angle k) piB)))))
        (Product.round11SineShiftByMachinPi inputs Endpoint.product Endpoint.quarterEqual (angle k))))
      (RP.<-respʳ-≃ (RP.≃-symm RP.0≃-0)
        (RP.neg-mono-< (interiorSinePositive (+ k / 15) p b)))

  nontrivialHalf : C._≈C_ (C.powC zeta 15) C.oneC → ⊥
  nontrivialHalf eq = RP.<-irrefl
    (RP.≃-trans (RP.≃-symm (C.reEquivalent halfOrder)) (C.reEquivalent eq))
    (RP.<-respˡ-≃ (RP.⋆-distrib-neg 1ℚᵘ)
      (RP.p<q⇒p⋆<q⋆ (U.- 1ℚᵘ) 1ℚᵘ
        (toWitness {a? = QP._<?_ (U.- 1ℚᵘ) 1ℚᵘ} _)))

  -- Fin 29 covers precisely the nonidentity exponents 1,...,29.
  noEarlierPower : (k : Fin.Fin 29) →
    C._≈C_ (C.powC zeta (suc (Fin.toℕ k))) C.oneC → ⊥
  noEarlierPower Fin.zero = nontrivialPositive 1 (powerPositiveImag 1 power1
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 1 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 1 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc Fin.zero) = nontrivialPositive 2 (powerPositiveImag 2 power2
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 2 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 2 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc Fin.zero)) = nontrivialPositive 3 (powerPositiveImag 3 power3
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 3 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 3 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = nontrivialPositive 4 (powerPositiveImag 4 power4
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 4 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 4 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = nontrivialPositive 5 (powerPositiveImag 5 power5
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 5 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 5 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = nontrivialPositive 6 (powerPositiveImag 6 power6
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 6 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 6 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = nontrivialPositive 7 (powerPositiveImag 7 power7
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 7 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 7 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = nontrivialPositive 8 (powerPositiveImag 8 power8
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 8 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 8 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) = nontrivialPositive 9 (powerPositiveImag 9 power9
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 9 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 9 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) = nontrivialPositive 10 (powerPositiveImag 10 power10
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 10 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 10 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) = nontrivialPositive 11 (powerPositiveImag 11 power11
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 11 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 11 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))) = nontrivialPositive 12 (powerPositiveImag 12 power12
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 12 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 12 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))) = nontrivialPositive 13 (powerPositiveImag 13 power13
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 13 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 13 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))))) = nontrivialPositive 14 (powerPositiveImag 14 power14
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 14 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 14 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))))) = nontrivialHalf
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))))))) = nontrivialNegative 16 (powerNegativeImag 16 1 power16
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 16 / 15) ⊗ p) ⊜ ((Κ (+ 1 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 1 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 1 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))))))) = nontrivialNegative 17 (powerNegativeImag 17 2 power17
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 17 / 15) ⊗ p) ⊜ ((Κ (+ 2 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 2 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 2 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))))))))) = nontrivialNegative 18 (powerNegativeImag 18 3 power18
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 18 / 15) ⊗ p) ⊜ ((Κ (+ 3 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 3 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 3 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))))))))) = nontrivialNegative 19 (powerNegativeImag 19 4 power19
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 19 / 15) ⊗ p) ⊜ ((Κ (+ 4 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 4 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 4 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))))))))))) = nontrivialNegative 20 (powerNegativeImag 20 5 power20
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 20 / 15) ⊗ p) ⊜ ((Κ (+ 5 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 5 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 5 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))))))))))) = nontrivialNegative 21 (powerNegativeImag 21 6 power21
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 21 / 15) ⊗ p) ⊜ ((Κ (+ 6 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 6 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 6 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))))))))))))) = nontrivialNegative 22 (powerNegativeImag 22 7 power22
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 22 / 15) ⊗ p) ⊜ ((Κ (+ 7 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 7 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 7 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))))))))))))) = nontrivialNegative 23 (powerNegativeImag 23 8 power23
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 23 / 15) ⊗ p) ⊜ ((Κ (+ 8 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 8 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 8 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))))))))))))))) = nontrivialNegative 24 (powerNegativeImag 24 9 power24
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 24 / 15) ⊗ p) ⊜ ((Κ (+ 9 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 9 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 9 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))))))))))))))) = nontrivialNegative 25 (powerNegativeImag 25 10 power25
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 25 / 15) ⊗ p) ⊜ ((Κ (+ 10 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 10 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 10 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))))))))))))))))) = nontrivialNegative 26 (powerNegativeImag 26 11 power26
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 26 / 15) ⊗ p) ⊜ ((Κ (+ 11 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 11 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 11 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))))))))))))))))) = nontrivialNegative 27 (powerNegativeImag 27 12 power27
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 27 / 15) ⊗ p) ⊜ ((Κ (+ 12 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 12 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 12 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))))))))))))))))))) = nontrivialNegative 28 (powerNegativeImag 28 13 power28
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 28 / 15) ⊗ p) ⊜ ((Κ (+ 13 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 13 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 13 / 15) 1ℚᵘ} _))
  noEarlierPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))))))))))))))))))) = nontrivialNegative 29 (powerNegativeImag 29 14 power29
    (let open RP.ℝ-Solver in solve 1 (λ p → (Κ (+ 29 / 15) ⊗ p) ⊜ ((Κ (+ 14 / 15) ⊗ p) ⊕ p)) RP.≃-refl piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 14 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 14 / 15) 1ℚᵘ} _))
