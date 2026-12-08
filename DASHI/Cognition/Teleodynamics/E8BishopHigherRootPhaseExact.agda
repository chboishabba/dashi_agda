module DASHI.Cognition.Teleodynamics.E8BishopHigherRootPhaseExact where

-- JMD/DASHI: actual original Machin exponential tower, not a new
-- primitive-root parameter. Classical roots of unity retain attribution.
-- Source-written, kernel acceptance pending.
open import Agda.Builtin.Nat using (Nat; zero; suc; _*_; _+_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ; _/_)
import Data.Rational.Unnormalised.Properties as QP
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
open import Data.Product using (Σ; _,_)
open import Data.Nat.DivMod as Div using (_/_; _%_; m≡m%n+[m/n]*n; m%n<n)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base as Nat using (s≤s; z≤n)
import Data.Nat.Properties as NP
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Analysis.BishopMachinPrimitiveThirtyPhaseExact as Thirty
import DASHI.Analysis.BishopMachinSelectedCyclotomicExact as Selected
import DASHI.Analysis.BishopMachinTwoPiPeriodFromImaginaryProductExact as Period
import DASHI.Cognition.Teleodynamics.E8BishopSpectralPhaseExact as S
import DASHI.Cognition.Teleodynamics.E8BishopSelectedSpectralWeldExact as W
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as F
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open C using (_≈C_; _*C_; powC; ≈C-refl; ≈C-sym; ≈C-trans; mulCongruent)

pow3 : Nat → Nat
pow3 zero = 1
pow3 (suc n) = pow3 n * 3

pow3Positive : ∀ n → 1 Nat.≤ pow3 n
pow3Positive zero = s≤s z≤n
pow3Positive (suc n) = NP.*-mono-≤ (pow3Positive n) (s≤s z≤n)

angle : Nat → R.ℝ
angle zero = Period.twoMachinPi
angle (suc n) = R._*_ (R._⋆ (+ 1 / 3)) (angle n)

angleTriple : ∀ n → R._≃_ (R._+_ (angle (suc n)) (R._+_ (angle (suc n)) (angle (suc n)))) (angle n)
angleTriple n =
  let open RP.ℝ-Solver in
  solve 1 (λ a → (Κ (+ 1 / 3) ⊗ a) ⊕ ((Κ (+ 1 / 3) ⊗ a) ⊕ (Κ (+ 1 / 3) ⊗ a)) ⊜ a)
    RP.≃-refl (angle n)

angleOne : R._≃_ (angle 1) (Selected.angle (+ 2 / 3))
angleOne =
  let open RP.ℝ-Solver in
  solve 1 (λ p → Κ (+ 1 / 3) ⊗ (p ⊕ p) ⊜ Κ (+ 2 / 3) ⊗ p)
    RP.≃-refl Selected.pi

module Actual (inputs : Round11.BishopCutset) where
  module Native = Thirty.Native inputs
  module Sel = Selected.Selected inputs
  module Weld = W.Actual inputs

  zeta : Nat → C.BishopComplex
  zeta n = S.phase inputs (angle n)

  cube : ∀ n → powC (zeta (suc n)) 3 ≈C zeta n
  cube n =
    let a = angle (suc n)
        z = zeta (suc n)
    in ≈C-trans (mulCongruent (≈C-refl z) (mulCongruent (≈C-refl z) (A.mulOneR z)))
      (≈C-trans (mulCongruent (≈C-refl z) (≈C-sym (S.phaseAdd inputs a a)))
        (≈C-trans (≈C-sym (S.phaseAdd inputs a (R._+_ a a)))
          (Native.phaseCong (angleTriple n))))

  zeroRoot : zeta zero ≈C C.oneC
  zeroRoot = Native.phaseTwoPi

  omegaRoot : zeta 1 ≈C S.embedCyclotomic F.omega
  omegaRoot = ≈C-trans (Native.phaseCong angleOne) Weld.omegaPhase

  omegaNotOne : zeta 1 ≈C C.oneC → ⊥
  omegaNotOne eq =
    let p = Sel.positive (+ 2 / 3)
          (toWitness {a? = QP._<?_ 0ℚᵘ (+ 2 / 3)} _)
          (toWitness {a? = QP._<?_ (+ 2 / 3) 1ℚᵘ} _)
        read = ≈C-trans (Native.phaseCong angleOne) (S.phaseCartesian inputs (Selected.angle (+ 2 / 3)))
        sinZero = C.imEquivalent (≈C-trans (≈C-sym read) eq)
    in RP.<-irrefl RP.≃-refl (RP.<-respʳ-≃ sinZero p)

  order : ∀ n → powC (zeta n) (pow3 n) ≈C C.oneC
  order zero = ≈C-trans (A.mulOneR (zeta zero)) zeroRoot
  order (suc n) =
    ≈C-trans (≈C-sym (A.powerMul (zeta (suc n)) 3 (pow3 n)))
      (≈C-trans (C.powCongruent (pow3 n) (cube n)) (order n))

  lastThird : ∀ n → powC (zeta (suc n)) (pow3 n) ≈C zeta 1
  lastThird zero = A.mulOneR (zeta 1)
  lastThird (suc n) =
    ≈C-trans (≈C-sym (A.powerMul (zeta (suc (suc n))) 3 (pow3 n)))
      (≈C-trans (C.powCongruent (pow3 n) (cube (suc n))) (lastThird n))

  carryRoot : ∀ n → powC (zeta (suc n)) (pow3 n) ≈C S.embedCyclotomic F.omega
  carryRoot n = ≈C-trans (lastThird n) omegaRoot

  notLastThird : ∀ n → powC (zeta (suc n)) (pow3 n) ≈C C.oneC → ⊥
  notLastThird n eq = omegaNotOne (≈C-trans (≈C-sym (lastThird n)) eq)

  unit : ∀ n → R._≃_ (S.normSq (zeta n)) R.1ℝ
  unit n = S.phaseUnit inputs (angle n)


  eqRead : ∀ {a b : C.BishopComplex} → a ≡ b → a ≈C b
  eqRead refl = ≈C-refl _

  onePower : ∀ k → powC C.oneC k ≈C C.oneC
  onePower zero = ≈C-refl _
  onePower (suc k) = ≈C-trans (mulCongruent (≈C-refl _) (onePower k)) (A.mulOneL _)

  omegaSquareNotOne : powC (zeta 1) 2 ≈C C.oneC → ⊥
  omegaSquareNotOne eq = omegaNotOne
    (≈C-trans (≈C-sym (A.mulOneR (zeta 1)))
      (≈C-trans (≈C-sym (mulCongruent (≈C-refl (zeta 1)) eq)) (order 1)))

  omegaModulo : ∀ k → powC (zeta 1) k ≈C powC (zeta 1) (k % 3)
  omegaModulo k =
    let w = zeta 1
        q = k / 3
        r = k % 3
        multipleOne = ≈C-trans (≈C-sym (A.powerMul w 3 q))
          (≈C-trans (C.powCongruent q (order 1)) (onePower q))
    in ≈C-trans (eqRead (cong (powC w) (m≡m%n+[m/n]*n k 3)))
      (≈C-trans (A.powerAdd w r (q * 3))
        (≈C-trans (mulCongruent (≈C-refl (powC w r)) multipleOne) (A.mulOneR (powC w r))))

  residueZero : ∀ k → powC (zeta 1) k ≈C C.oneC → k % 3 ≡ zero
  residueZero k eq with k % 3 | m%n<n k 3 | omegaModulo k
  ... | zero | b | read = refl
  ... | suc zero | b | read =
    ⊥-elim (omegaNotOne (≈C-trans (≈C-sym (A.mulOneR (zeta 1))) (≈C-trans (≈C-sym read) eq)))
  ... | suc (suc zero) | b | read =
    ⊥-elim (omegaSquareNotOne (≈C-trans (≈C-sym read) eq))
  ... | suc (suc (suc j)) | s≤s (s≤s (s≤s ())) | read

  -- Raise a purported period to the actual last-third exponent.
  -- Interchange the two natural powers, then use the original omega.
  omegaPeriod : ∀ n k → powC (zeta (suc n)) k ≈C C.oneC → powC (zeta 1) k ≈C C.oneC
  omegaPeriod n k eq =
    let z = zeta (suc n)
        h = pow3 n
    in ≈C-trans (C.powCongruent k (≈C-sym (lastThird n)))
      (≈C-trans (A.powerMul z h k)
        (≈C-trans (eqRead (cong (powC z) (NP.*-comm k h)))
          (≈C-trans (≈C-sym (A.powerMul z k h))
            (≈C-trans (C.powCongruent h eq) (onePower h)))))

  dividePeriod : ∀ n k → powC (zeta n) k ≈C C.oneC →
    Σ Nat (λ q → k ≡ q * pow3 n)
  dividePeriod zero k eq = k , sym (NP.*-identityʳ k)
  dividePeriod (suc n) k eq =
    let z = zeta (suc n)
        q = k / 3
        digit = residueZero k (omegaPeriod n k eq)
        kEq = trans (m≡m%n+[m/n]*n k 3) (cong (λ t → t + q * 3) digit)
        coarseEq = ≈C-trans (C.powCongruent q (≈C-sym (cube n)))
          (≈C-trans (A.powerMul z 3 q)
            (≈C-trans (eqRead (cong (powC z) (sym kEq))) eq))
    in finish n k q kEq (dividePeriod n q coarseEq)
    where
    finish : ∀ n k q → k ≡ q * 3 → Σ Nat (λ j → q ≡ j * pow3 n) →
      Σ Nat (λ j → k ≡ j * pow3 (suc n))
    finish n k q kEq (j , qEq) =
      j , trans kEq (trans (cong (λ t → t * 3) qEq) (NP.*-assoc j (pow3 n) 3))

  multiplePeriod : ∀ n k q → k ≡ q * pow3 n → powC (zeta n) k ≈C C.oneC
  multiplePeriod n k q eq =
    ≈C-trans (eqRead (cong (powC (zeta n)) eq))
      (≈C-trans (≈C-sym (A.powerMul (zeta n) (pow3 n) q))
        (≈C-trans (C.powCongruent q (order n)) (onePower q)))

-- Full witnessed period iff for every natural exponent. No least-order
-- search, primality oracle, or unproved primitive-root premise.
