module DASHI.Algebra.Quantum.ShorNativeAllOrderCarrierExact where

-- Instantiate the ORIGINAL monic remainder and phase producer at every
-- positive order. This is a coefficient construction and root-cycle
-- law, not yet the faithful complex norm/primitive-character authority.
open import DASHI.Core.Prelude
open import Data.Maybe.Base using (just)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Base as Rat
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; :-_; con; _:=_)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact
open import DASHI.Algebra.Quantum.ShorRationalPolynomialExtensionalityExact using (constantEval)
open import DASHI.Algebra.Quantum.ShorRationalPolynomialDegreeExact using (NativeReflect)
open import DASHI.Algebra.Quantum.ShorNativeMonicFactorReceiptExact using (familyTable; factorList; factorListEval; Build)
open import DASHI.Algebra.Quantum.ShorNativeFamilyIndexWeldExact using (fromSelectedFamily; factorSelected)
open import DASHI.Algebra.Quantum.ShorNativeAllOrderFamilyExact using (nativeTails; nativeLaw)
open import DASHI.Algebra.Quantum.ShorNativeBinomialApartExact using (natQ; natQPositive)
open import DASHI.Algebra.Quantum.ShorReducedMonicPowerReceiptExact using (Power)

module Family = Build (fromSelectedFamily nativeTails nativeLaw)

rawPower : Nat → Poly
rawPower k = shift (1ℚ ∷ []) k

rawPowerEval : ∀ k x → eval x (rawPower k) ≡ pow x k
rawPowerEval k x = trans (evalShift x (1ℚ ∷ []) k)
  (trans (cong (_⊗ pow x k) (constantEval x 1ℚ)) (RP.*-identityˡ _))

module Order (n : Nat) where
  ps = nativeTails n
  module P = Power ps
  module R = NativeReflect ps
  module Q = R.R
  module C = R.C

  modulusExact : cyclotomic (suc n) ≡ just C.p
  modulusExact = Family.cyclotomicExact n

  rootExact : Arithmetic.root C.p ≡ just (C.coefficients C.rootR)
  rootExact = P.rootExact

  phaseExact : ∀ i j → Arithmetic.phase C.p i j ≡
    just (C.coefficients (P.phaseR i j))
  phaseExact = P.phaseExact

  powerWitness : ∀ k → Q._~_ (rawPower k) (C.coefficients (P.rootPowerR k))
  powerWitness zero = Q.reduction (1ℚ ∷ [])
  powerWitness (suc k) = Q.trans~
    (Q.fromEvaluation (rawPower (suc k)) (mul (rawPower 1) (rawPower k)) identity)
    (Q.trans~ (Q.mul~ (Q.reduction (rawPower 1)) (powerWitness k))
      (Q.reduction (mul (C.coefficients C.rootR) (C.coefficients (P.rootPowerR k)))))
    where
      identity : ∀ x → eval x (rawPower (suc k)) ≡ eval x (mul (rawPower 1) (rawPower k))
      identity x = trans (rawPowerEval (suc k) x)
        (trans (sym (cong₂ _⊗_ (trans (rawPowerEval 1 x) (RP.*-identityʳ x))
          (rawPowerEval k x))) (sym (evalMul x (rawPower 1) (rawPower k))))

  rootRelation : Q._~_ (rawPower (suc n)) (1ℚ ∷ [])
  rootRelation = factorList (suc n) (familyTable nativeTails n) , witness
    where
      factorEq : ∀ x → pow x (suc n) ⊕ negR 1ℚ ≡
        eval x C.p ⊗ eval x (factorList (suc n) (familyTable nativeTails n))
      factorEq x = trans (nativeLaw n x)
        (trans (cong (_⊗ eval x C.p) (sym (factorSelected nativeTails (suc n) n x)))
          (trans (RP.*-comm _ _)
            (cong (eval x C.p ⊗_) (sym (factorListEval (suc n) (familyTable nativeTails n) x)))))

      witness : ∀ x → eval x (rawPower (suc n)) ≡
        eval x (1ℚ ∷ []) ⊕ eval x C.p ⊗ eval x (factorList (suc n) (familyTable nativeTails n))
      witness x = trans (rawPowerEval (suc n) x)
        (trans (solve 1 (λ a → a := con 1ℚ :+ (a :+ con (negR 1ℚ))) refl (pow x (suc n)))
          (cong₂ _⊕_ (sym (constantEval x 1ℚ)) (factorEq x)))

  rootCycle : C._≈_ (P.rootPowerR (suc n)) C.oneR
  rootCycle = R.unique (P.rootPowerR (suc n)) C.oneR
    (Q.trans~ (Q.sym~ (powerWitness (suc n))) (Q.trans~ rootRelation (Q.reduction (1ℚ ∷ []))))

-- Order 4N is chosen from the ACTUAL inhabited native family. The
-- same reduced list contains the folded normalization and the phases.
module Enlarged (n : Nat) where
  module O = Order (fourIndex n)
  module C = O.C
  module P = O.P

  foldedR : C.Reduced
  foldedR = C.reduce (normalizationFoldedInput n)

  foldedExact : normalizationNumeratorFolded (suc n) ≡
    just (C.coefficients foldedR , 2 * suc n)
  foldedExact rewrite O.modulusExact | C.reduceExact (normalizationFoldedInput n) = refl

  denominator : ℚ
  denominator = natQ (2 * suc n)

  denominatorPositive : Rat._<_ 0ℚ denominator
  denominatorPositive = natQPositive (n + 1 * suc n)

  denominatorNonzero : ¬ (denominator ≡ 0ℚ)
  denominatorNonzero h = RP.<⇒≢ denominatorPositive (sym h)

  inverseDenominator : ℚ
  inverseDenominator = Rat.1/_ denominator {{Rat.≢-nonZero denominatorNonzero}}

  alphaR : C.Reduced
  alphaR = C.reduce (scale inverseDenominator (C.coefficients foldedR))

  alphaExact : remainder C.p (scale inverseDenominator (C.coefficients foldedR)) ≡
    just (C.coefficients alphaR)
  alphaExact = C.reduceExact (scale inverseDenominator (C.coefficients foldedR))

  forwardPhase : Nat → Nat → C.Reduced
  forwardPhase i j = P.rootPowerR (4 * (i * j))

  forwardPhaseExact : ∀ i j → Arithmetic.rootPower C.p (4 * (i * j)) ≡
    just (C.coefficients (forwardPhase i j))
  forwardPhaseExact i j = P.rootPowerExact (4 * (i * j))

  -- Remaining R2/R3: faithful positive primitive root, alpha square,
  -- conjugation and norm interpretation, and original event receiver.
