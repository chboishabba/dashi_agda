module DASHI.Cognition.Teleodynamics.T5E8NativeBishopCyclotomicModesExact where

-- Johl Brown / DASHI: native original Machin phase roots for the
-- existing integral Coxeter chart. Classical cyclotomic factors,
-- E8 exponents, and golden decomposition retain prior art.
-- Source-written, exact-head kernel acceptance outstanding.
open import Agda.Builtin.Nat using (Nat; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ; _/_)
import Data.Rational.Unnormalised.Properties as QP
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Data.Sum.Base using (inj₁; inj₂)
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopMachinPrimitiveThirtyPhaseExact as Thirty
import DASHI.Analysis.BishopMachinThirdFifthAngleExact as Golden
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Emb
import DASHI.Analysis.BishopComplexNonzeroFromComponentExact as Apart
import DASHI.Foundations.BishopGoldenRatioCarrierExact as Phi
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as Q
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open C using (BishopComplex; complex; zeroC; oneC; powC; _+C_; _*C_; _≈C_; ≈C-refl; ≈C-trans; ≈C-sym; addCongruent; mulCongruent)

phi30 : P.Poly
phi30 = Q.oneC ∷ Q.oneC ∷ Q.zeroC ∷ Q.negC Q.oneC ∷
  Q.negC Q.oneC ∷ Q.negC Q.oneC ∷ Q.zeroC ∷ Q.oneC ∷ Q.oneC ∷ []

plusPower : Nat → P.Poly
plusPower n = P.addP (P.monomial n Q.oneC) (Q.oneC ∷ [])

-- Literal rational polynomial equality, not equality of approximations.
factorIdentity : P.mulP (P.mulP (plusPower 3) (plusPower 5)) phi30
  ≡ P.mulP (plusPower 1) (plusPower 15)
factorIdentity = refl

evalCong : ∀ {p q} z → p ≡ q → A.eval p z ≈C A.eval q z
evalCong z refl = ≈C-refl (A.eval _ z)

evalPlus : ∀ n z → A.eval (plusPower n) z ≈C powC z n +C oneC
evalPlus n z =
  ≈C-trans (A.evalAdd (P.monomial n Q.oneC) (Q.oneC ∷ []) z)
    (addCongruent
      (≈C-trans (A.evalMonomial n Q.oneC z) (A.mulOneR (powC z n)))
      (A.evalConstant Q.oneC z))

factorRead : ∀ z → (A.eval (plusPower 3) z *C A.eval (plusPower 5) z) *C A.eval phi30 z
  ≈C A.eval (plusPower 1) z *C A.eval (plusPower 15) z
factorRead z =
  ≈C-trans (mulCongruent (≈C-sym (A.evalMul (plusPower 3) (plusPower 5) z)) (≈C-refl (A.eval phi30 z)))
    (≈C-trans (≈C-sym (A.evalMul (P.mulP (plusPower 3) (plusPower 5)) phi30 z))
      (≈C-trans (evalCong z factorIdentity) (A.evalMul (plusPower 1) (plusPower 15) z)))

plusApart : ∀ n z → R._≄0 (C.im (powC z n)) → R._≄0 (C.im (A.eval (plusPower n) z))
plusApart n z p =
  Apart.apartCongruent
    (RP.≃-symm (RP.≃-trans (C.imEquivalent (evalPlus n z)) (RP.+-identityʳ (C.im (powC z n)))))
    p

-- Same-object cyclotomic annihilation by constructive cancellation of
-- the two actual nonzero factors. No root-minimal-polynomial assumption.
rootPhi30 : ∀ z → powC z 15 ≈C C.negC oneC →
  R._≄0 (C.im (powC z 3)) → R._≄0 (C.im (powC z 5)) →
  A.eval phi30 z ≈C zeroC
rootPhi30 z half apart3 apart5 =
  let
    a = A.eval (plusPower 3) z
    b = A.eval (plusPower 5) z
    c = A.eval phi30 z
    zero15 = ≈C-trans (evalPlus 15 z)
      (≈C-trans (addCongruent half (≈C-refl oneC)) (A.negOnePlusOne oneC))
    productZero = ≈C-trans (≈C-sym (A.mulAssoc a b c))
      (≈C-trans (factorRead z)
        (≈C-trans (mulCongruent (≈C-refl (A.eval (plusPower 1) z)) zero15)
          (A.mulZeroR (A.eval (plusPower 1) z))))
  in A.cancelImaginaryApart b c (plusApart 5 z apart5)
    (A.cancelImaginaryApart a (b *C c) (plusApart 3 z apart3) productZero)

data Mode : Set where
  m1 m7 m11 m13 m17 m19 m23 m29 : Mode

exponent : Mode → Nat
exponent m1 = 1
exponent m7 = 7
exponent m11 = 11
exponent m13 = 13
exponent m17 = 17
exponent m19 = 19
exponent m23 = 23
exponent m29 = 29

module Native (inputs : Round11.BishopCutset) where
  module Phase = Thirty.Native inputs
  module G = Golden.Native inputs
  open Phase using (zeta; phase; phaseRead)

  mode : Mode → BishopComplex
  mode m = powC zeta (exponent m)

  reduce30 : ∀ n → powC zeta (30 + n) ≈C powC zeta n
  reduce30 n = ≈C-trans (A.powerAdd zeta 30 n)
    (≈C-trans (mulCongruent Phase.orderThirty (≈C-refl (powC zeta n)))
      (A.mulOneL (powC zeta n)))

  modePhase : ∀ m → mode m ≈C phase (Thirty.angle (exponent m))
  modePhase m1 = Phase.power1
  modePhase m7 = Phase.power7
  modePhase m11 = Phase.power11
  modePhase m13 = Phase.power13
  modePhase m17 = Phase.power17
  modePhase m19 = Phase.power19
  modePhase m23 = Phase.power23
  modePhase m29 = Phase.power29

  residue3 : Mode → Nat
  residue3 m1 = 3
  residue3 m7 = 21
  residue3 m11 = 3
  residue3 m13 = 9
  residue3 m17 = 21
  residue3 m19 = 27
  residue3 m23 = 9
  residue3 m29 = 27

  modePower3 : ∀ m → powC (mode m) 3 ≈C powC zeta (residue3 m)
  modePower3 m1 = A.powerMul zeta 1 3
  modePower3 m7 = A.powerMul zeta 7 3
  modePower3 m11 = ≈C-trans (A.powerMul zeta 11 3) (reduce30 3)
  modePower3 m13 = ≈C-trans (A.powerMul zeta 13 3) (reduce30 9)
  modePower3 m17 = ≈C-trans (A.powerMul zeta 17 3) (reduce30 21)
  modePower3 m19 = ≈C-trans (A.powerMul zeta 19 3) (reduce30 27)
  modePower3 m23 = ≈C-trans (≈C-trans (A.powerMul zeta 23 3) (reduce30 39)) (reduce30 9)
  modePower3 m29 = ≈C-trans (≈C-trans (A.powerMul zeta 29 3) (reduce30 57)) (reduce30 27)

  residue5 : Mode → Nat
  residue5 m1 = 5
  residue5 m7 = 5
  residue5 m11 = 25
  residue5 m13 = 5
  residue5 m17 = 25
  residue5 m19 = 5
  residue5 m23 = 25
  residue5 m29 = 25

  modePower5 : ∀ m → powC (mode m) 5 ≈C powC zeta (residue5 m)
  modePower5 m1 = A.powerMul zeta 1 5
  modePower5 m7 = ≈C-trans (A.powerMul zeta 7 5) (reduce30 5)
  modePower5 m11 = ≈C-trans (A.powerMul zeta 11 5) (reduce30 25)
  modePower5 m13 = ≈C-trans (≈C-trans (A.powerMul zeta 13 5) (reduce30 35)) (reduce30 5)
  modePower5 m17 = ≈C-trans (≈C-trans (A.powerMul zeta 17 5) (reduce30 55)) (reduce30 25)
  modePower5 m19 = ≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 19 5) (reduce30 65)) (reduce30 35)) (reduce30 5)
  modePower5 m23 = ≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 23 5) (reduce30 85)) (reduce30 55)) (reduce30 25)
  modePower5 m29 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 29 5) (reduce30 115)) (reduce30 85)) (reduce30 55)) (reduce30 25)

  residue6 : Mode → Nat
  residue6 m1 = 6
  residue6 m7 = 12
  residue6 m11 = 6
  residue6 m13 = 18
  residue6 m17 = 12
  residue6 m19 = 24
  residue6 m23 = 18
  residue6 m29 = 24

  modePower6 : ∀ m → powC (mode m) 6 ≈C powC zeta (residue6 m)
  modePower6 m1 = A.powerMul zeta 1 6
  modePower6 m7 = ≈C-trans (A.powerMul zeta 7 6) (reduce30 12)
  modePower6 m11 = ≈C-trans (≈C-trans (A.powerMul zeta 11 6) (reduce30 36)) (reduce30 6)
  modePower6 m13 = ≈C-trans (≈C-trans (A.powerMul zeta 13 6) (reduce30 48)) (reduce30 18)
  modePower6 m17 = ≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 17 6) (reduce30 72)) (reduce30 42)) (reduce30 12)
  modePower6 m19 = ≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 19 6) (reduce30 84)) (reduce30 54)) (reduce30 24)
  modePower6 m23 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 23 6) (reduce30 108)) (reduce30 78)) (reduce30 48)) (reduce30 18)
  modePower6 m29 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 29 6) (reduce30 144)) (reduce30 114)) (reduce30 84)) (reduce30 54)) (reduce30 24)

  residue15 : Mode → Nat
  residue15 m1 = 15
  residue15 m7 = 15
  residue15 m11 = 15
  residue15 m13 = 15
  residue15 m17 = 15
  residue15 m19 = 15
  residue15 m23 = 15
  residue15 m29 = 15

  modePower15 : ∀ m → powC (mode m) 15 ≈C powC zeta (residue15 m)
  modePower15 m1 = A.powerMul zeta 1 15
  modePower15 m7 = ≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 7 15) (reduce30 75)) (reduce30 45)) (reduce30 15)
  modePower15 m11 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 11 15) (reduce30 135)) (reduce30 105)) (reduce30 75)) (reduce30 45)) (reduce30 15)
  modePower15 m13 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 13 15) (reduce30 165)) (reduce30 135)) (reduce30 105)) (reduce30 75)) (reduce30 45)) (reduce30 15)
  modePower15 m17 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 17 15) (reduce30 225)) (reduce30 195)) (reduce30 165)) (reduce30 135)) (reduce30 105)) (reduce30 75)) (reduce30 45)) (reduce30 15)
  modePower15 m19 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 19 15) (reduce30 255)) (reduce30 225)) (reduce30 195)) (reduce30 165)) (reduce30 135)) (reduce30 105)) (reduce30 75)) (reduce30 45)) (reduce30 15)
  modePower15 m23 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 23 15) (reduce30 315)) (reduce30 285)) (reduce30 255)) (reduce30 225)) (reduce30 195)) (reduce30 165)) (reduce30 135)) (reduce30 105)) (reduce30 75)) (reduce30 45)) (reduce30 15)
  modePower15 m29 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 29 15) (reduce30 405)) (reduce30 375)) (reduce30 345)) (reduce30 315)) (reduce30 285)) (reduce30 255)) (reduce30 225)) (reduce30 195)) (reduce30 165)) (reduce30 135)) (reduce30 105)) (reduce30 75)) (reduce30 45)) (reduce30 15)

  residue24 : Mode → Nat
  residue24 m1 = 24
  residue24 m7 = 18
  residue24 m11 = 24
  residue24 m13 = 12
  residue24 m17 = 18
  residue24 m19 = 6
  residue24 m23 = 12
  residue24 m29 = 6

  modePower24 : ∀ m → powC (mode m) 24 ≈C powC zeta (residue24 m)
  modePower24 m1 = A.powerMul zeta 1 24
  modePower24 m7 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 7 24) (reduce30 138)) (reduce30 108)) (reduce30 78)) (reduce30 48)) (reduce30 18)
  modePower24 m11 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 11 24) (reduce30 234)) (reduce30 204)) (reduce30 174)) (reduce30 144)) (reduce30 114)) (reduce30 84)) (reduce30 54)) (reduce30 24)
  modePower24 m13 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 13 24) (reduce30 282)) (reduce30 252)) (reduce30 222)) (reduce30 192)) (reduce30 162)) (reduce30 132)) (reduce30 102)) (reduce30 72)) (reduce30 42)) (reduce30 12)
  modePower24 m17 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 17 24) (reduce30 378)) (reduce30 348)) (reduce30 318)) (reduce30 288)) (reduce30 258)) (reduce30 228)) (reduce30 198)) (reduce30 168)) (reduce30 138)) (reduce30 108)) (reduce30 78)) (reduce30 48)) (reduce30 18)
  modePower24 m19 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 19 24) (reduce30 426)) (reduce30 396)) (reduce30 366)) (reduce30 336)) (reduce30 306)) (reduce30 276)) (reduce30 246)) (reduce30 216)) (reduce30 186)) (reduce30 156)) (reduce30 126)) (reduce30 96)) (reduce30 66)) (reduce30 36)) (reduce30 6)
  modePower24 m23 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 23 24) (reduce30 522)) (reduce30 492)) (reduce30 462)) (reduce30 432)) (reduce30 402)) (reduce30 372)) (reduce30 342)) (reduce30 312)) (reduce30 282)) (reduce30 252)) (reduce30 222)) (reduce30 192)) (reduce30 162)) (reduce30 132)) (reduce30 102)) (reduce30 72)) (reduce30 42)) (reduce30 12)
  modePower24 m29 = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul zeta 29 24) (reduce30 666)) (reduce30 636)) (reduce30 606)) (reduce30 576)) (reduce30 546)) (reduce30 516)) (reduce30 486)) (reduce30 456)) (reduce30 426)) (reduce30 396)) (reduce30 366)) (reduce30 336)) (reduce30 306)) (reduce30 276)) (reduce30 246)) (reduce30 216)) (reduce30 186)) (reduce30 156)) (reduce30 126)) (reduce30 96)) (reduce30 66)) (reduce30 36)) (reduce30 6)

  modeHalf : ∀ m → powC (mode m) 15 ≈C C.negC oneC
  modeHalf m1 = ≈C-trans (modePower15 m1) Phase.halfOrder
  modeHalf m7 = ≈C-trans (modePower15 m7) Phase.halfOrder
  modeHalf m11 = ≈C-trans (modePower15 m11) Phase.halfOrder
  modeHalf m13 = ≈C-trans (modePower15 m13) Phase.halfOrder
  modeHalf m17 = ≈C-trans (modePower15 m17) Phase.halfOrder
  modeHalf m19 = ≈C-trans (modePower15 m19) Phase.halfOrder
  modeHalf m23 = ≈C-trans (modePower15 m23) Phase.halfOrder
  modeHalf m29 = ≈C-trans (modePower15 m29) Phase.halfOrder

  apart3 : R._≄0 (C.im (powC zeta 3))
  apart3 = inj₂ (Phase.powerPositiveImag 3 Phase.power3
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 3 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 3 / 15) 1ℚᵘ} _))

  apart5 : R._≄0 (C.im (powC zeta 5))
  apart5 = inj₂ (Phase.powerPositiveImag 5 Phase.power5
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 5 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 5 / 15) 1ℚᵘ} _))

  apart9 : R._≄0 (C.im (powC zeta 9))
  apart9 = inj₂ (Phase.powerPositiveImag 9 Phase.power9
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 9 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 9 / 15) 1ℚᵘ} _))

  apart21 : R._≄0 (C.im (powC zeta 21))
  apart21 = inj₁ (Phase.powerNegativeImag 21 6 Phase.power21
    (let open RP.ℝ-Solver in solve 1
      (λ p → (Κ (+ 21 / 15) ⊗ p) ⊜ ((Κ (+ 6 / 15) ⊗ p) ⊕ p)) RP.≃-refl Thirty.piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 6 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 6 / 15) 1ℚᵘ} _))

  apart25 : R._≄0 (C.im (powC zeta 25))
  apart25 = inj₁ (Phase.powerNegativeImag 25 10 Phase.power25
    (let open RP.ℝ-Solver in solve 1
      (λ p → (Κ (+ 25 / 15) ⊗ p) ⊜ ((Κ (+ 10 / 15) ⊗ p) ⊕ p)) RP.≃-refl Thirty.piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 10 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 10 / 15) 1ℚᵘ} _))

  apart27 : R._≄0 (C.im (powC zeta 27))
  apart27 = inj₁ (Phase.powerNegativeImag 27 12 Phase.power27
    (let open RP.ℝ-Solver in solve 1
      (λ p → (Κ (+ 27 / 15) ⊗ p) ⊜ ((Κ (+ 12 / 15) ⊗ p) ⊕ p)) RP.≃-refl Thirty.piB)
    (toWitness {a? = QP._<?_ 0ℚᵘ (+ 12 / 15)} _)
    (toWitness {a? = QP._<?_ (+ 12 / 15) 1ℚᵘ} _))

  modeApart3 : ∀ m → R._≄0 (C.im (powC (mode m) 3))
  modeApart3 m1 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower3 m1))) apart3
  modeApart3 m7 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower3 m7))) apart21
  modeApart3 m11 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower3 m11))) apart3
  modeApart3 m13 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower3 m13))) apart9
  modeApart3 m17 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower3 m17))) apart21
  modeApart3 m19 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower3 m19))) apart27
  modeApart3 m23 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower3 m23))) apart9
  modeApart3 m29 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower3 m29))) apart27

  modeApart5 : ∀ m → R._≄0 (C.im (powC (mode m) 5))
  modeApart5 m1 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower5 m1))) apart5
  modeApart5 m7 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower5 m7))) apart5
  modeApart5 m11 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower5 m11))) apart25
  modeApart5 m13 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower5 m13))) apart5
  modeApart5 m17 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower5 m17))) apart25
  modeApart5 m19 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower5 m19))) apart5
  modeApart5 m23 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower5 m23))) apart25
  modeApart5 m29 = Apart.apartCongruent (RP.≃-symm (C.imEquivalent (modePower5 m29))) apart25

  allModePhi30 : ∀ m → A.eval phi30 (mode m) ≈C zeroC
  allModePhi30 m = rootPhi30 (mode m) (modeHalf m) (modeApart3 m) (modeApart5 m)

  -- Actual golden polynomial evaluation (the original inflation actor).
  inflationMode : Mode → BishopComplex
  inflationMode m = (oneC +C powC (mode m) 6) +C powC (mode m) 24

  pair24 : C.BishopComplex
  pair24 = G.Phase.trigPair (Thirty.angle 24)

  pair24Conjugate : pair24 ≈C C.conjugate G.pair6
  pair24Conjugate = G.pairComplement (Thirty.angle 24) (Thirty.angle 6)
    (let open RP.ℝ-Solver in solve 1
      (λ p → (Κ (+ 24 / 15) ⊗ p) ⊜ ((⊝ (Κ (+ 6 / 15) ⊗ p)) ⊕ (p ⊕ p)))
      RP.≃-refl Thirty.piB)

  sumConjugate : ∀ z → (oneC +C z) +C C.conjugate z ≈C complex (R._+_ R.1ℝ (R._+_ (C.re z) (C.re z))) R.0ℝ
  sumConjugate (complex a b) =
    let open RP.ℝ-Solver in C.complex-equivalent
      (solve 1 (λ a → (Κ 1ℚᵘ ⊕ a) ⊕ a ⊜ Κ 1ℚᵘ ⊕ (a ⊕ a)) RP.≃-refl a)
      (solve 1 (λ b → (Κ 0ℚᵘ ⊕ b) ⊕ (⊝ b) ⊜ Κ 0ℚᵘ) RP.≃-refl b)

  sumConjugateReverse : ∀ z → (oneC +C C.conjugate z) +C z ≈C complex (R._+_ R.1ℝ (R._+_ (C.re z) (C.re z))) R.0ℝ
  sumConjugateReverse (complex a b) =
    let open RP.ℝ-Solver in C.complex-equivalent
      (solve 1 (λ a → (Κ 1ℚᵘ ⊕ a) ⊕ a ⊜ Κ 1ℚᵘ ⊕ (a ⊕ a)) RP.≃-refl a)
      (solve 1 (λ b → (Κ 0ℚᵘ ⊕ (⊝ b)) ⊕ b ⊜ Κ 0ℚᵘ) RP.≃-refl b)

  goldenEigenvalue : Mode → R.ℝ
  goldenEigenvalue m1 = Phi.bishopPhi
  goldenEigenvalue m7 = R._-_ R.1ℝ Phi.bishopPhi
  goldenEigenvalue m11 = Phi.bishopPhi
  goldenEigenvalue m13 = R._-_ R.1ℝ Phi.bishopPhi
  goldenEigenvalue m17 = R._-_ R.1ℝ Phi.bishopPhi
  goldenEigenvalue m19 = Phi.bishopPhi
  goldenEigenvalue m23 = R._-_ R.1ℝ Phi.bishopPhi
  goldenEigenvalue m29 = Phi.bishopPhi

  read6 : powC zeta 6 ≈C G.pair6
  read6 = ≈C-trans Phase.power6 (phaseRead (Thirty.angle 6))

  read12 : powC zeta 12 ≈C G.pair12
  read12 = ≈C-trans Phase.power12 (phaseRead (Thirty.angle 12))

  read18 : powC zeta 18 ≈C C.conjugate G.pair12
  read18 = ≈C-trans Phase.power18 (≈C-trans (phaseRead (Thirty.angle 18)) G.opposite12)

  read24 : powC zeta 24 ≈C C.conjugate G.pair6
  read24 = ≈C-trans Phase.power24 (≈C-trans (phaseRead (Thirty.angle 24)) pair24Conjugate)

  allGoldenEigenvalues : ∀ m → inflationMode m ≈C complex (goldenEigenvalue m) R.0ℝ
  allGoldenEigenvalues m1 =
    ≈C-trans (addCongruent (addCongruent (≈C-refl oneC) (≈C-trans (modePower6 m1) read6))
      (≈C-trans (modePower24 m1) read24))
      (≈C-trans (sumConjugate G.pair6)
        (C.complex-equivalent G.inflationIsPhi RP.≃-refl))
  allGoldenEigenvalues m7 =
    ≈C-trans (addCongruent (addCongruent (≈C-refl oneC) (≈C-trans (modePower6 m7) read12))
      (≈C-trans (modePower24 m7) read18))
      (≈C-trans (sumConjugate G.pair12)
        (C.complex-equivalent G.internalIsConjugate RP.≃-refl))
  allGoldenEigenvalues m11 =
    ≈C-trans (addCongruent (addCongruent (≈C-refl oneC) (≈C-trans (modePower6 m11) read6))
      (≈C-trans (modePower24 m11) read24))
      (≈C-trans (sumConjugate G.pair6)
        (C.complex-equivalent G.inflationIsPhi RP.≃-refl))
  allGoldenEigenvalues m13 =
    ≈C-trans (addCongruent (addCongruent (≈C-refl oneC) (≈C-trans (modePower6 m13) read18))
      (≈C-trans (modePower24 m13) read12))
      (≈C-trans (sumConjugateReverse G.pair12)
        (C.complex-equivalent G.internalIsConjugate RP.≃-refl))
  allGoldenEigenvalues m17 =
    ≈C-trans (addCongruent (addCongruent (≈C-refl oneC) (≈C-trans (modePower6 m17) read12))
      (≈C-trans (modePower24 m17) read18))
      (≈C-trans (sumConjugate G.pair12)
        (C.complex-equivalent G.internalIsConjugate RP.≃-refl))
  allGoldenEigenvalues m19 =
    ≈C-trans (addCongruent (addCongruent (≈C-refl oneC) (≈C-trans (modePower6 m19) read24))
      (≈C-trans (modePower24 m19) read6))
      (≈C-trans (sumConjugateReverse G.pair6)
        (C.complex-equivalent G.inflationIsPhi RP.≃-refl))
  allGoldenEigenvalues m23 =
    ≈C-trans (addCongruent (addCongruent (≈C-refl oneC) (≈C-trans (modePower6 m23) read18))
      (≈C-trans (modePower24 m23) read12))
      (≈C-trans (sumConjugateReverse G.pair12)
        (C.complex-equivalent G.internalIsConjugate RP.≃-refl))
  allGoldenEigenvalues m29 =
    ≈C-trans (addCongruent (addCongruent (≈C-refl oneC) (≈C-trans (modePower6 m29) read24))
      (≈C-trans (modePower24 m29) read6))
      (≈C-trans (sumConjugateReverse G.pair6)
        (C.complex-equivalent G.inflationIsPhi RP.≃-refl))
