module DASHI.Algebra.Quantum.ShorNativeAllOrderCarrierExact where

-- Instantiate the ORIGINAL monic remainder and phase producer at every
-- positive order. This is a coefficient construction and root-cycle
-- law, not yet the faithful complex norm/primitive-character authority.
open import DASHI.Core.Prelude
open import Data.Maybe.Base using (just)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Base as Rat
import Data.Rational.Properties as RP
open import Data.Nat.Base using (nonZero)
import Data.Nat.DivMod as DM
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

open import DASHI.Algebra.Quantum.ShorNativeFamilyIndexWeldExact using (BuiltThrough; buildTrace)
open import DASHI.Algebra.Quantum.ShorNativeProperProductExact using
  (ApartP; apartProduct; selectedPolys; selectedProduct; productP; binomialEval)
open import DASHI.Algebra.Quantum.ShorNativeAllOrderFamilyExact using
  (allNewApart; filterAllApart; completeAt)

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

  -- Every smaller positive binomial is a product of earlier actual
  -- factors. The native pairwise apartness induction pays its inverse
  -- difference in the quotient; no arbitrary field inverse is needed.
  previous : Table
  previous = familyTable nativeTails n

  previousTrace : BuiltThrough n previous
  previousTrace = buildTrace n previous (Family.buildExact n)

  conserved : ∀ x → factorProduct (suc n) previous x ⊗ eval x C.p ≡
    eval x (xnMinusOne (suc n))
  conserved = properDivisorConservation (suc n) previous
    (xnMinusOne (suc n)) C.p (Family.stepExact n)

  smallerApart : ∀ k → suc k ≤ n → ApartP C.p (xnMinusOne (suc k))
  smallerApart k le with apartProduct C.p (selectedPolys (suc k) previous)
    (filterAllApart (suc k) C.p previous
      (allNewApart n previous C.p previousTrace conserved previousTrace ≤-refl))
  ... | u , v , h = u , v , λ x →
    trans (cong (eval x C.p ⊗ eval x u ⊕_)
      (cong (_⊗ eval x v)
        (sym (trans (selectedProduct (suc k) previous x)
          (completeAt k previousTrace le x))))) (h x)

  differenceWitness : ∀ k → suc k ≤ n → Σ Poly (λ v →
    Q._~_ (mul v (rawPower (suc k))) (add v (1ℚ ∷ [])))
  differenceWitness k le with smallerApart k le
  ... | u , v , h = v , neg u , λ x →
    trans (evalMul x v (rawPower (suc k)))
      (trans (cong (eval x v ⊗_) (rawPowerEval (suc k) x))
        (trans (solve 4 (λ a b z u → b :* z :=
          (b :+ (a :* u :+ (z :+ con (negR 1ℚ)) :* b)) :+
          a :* (con (negR 1ℚ) :* u))
          refl (eval x C.p) (eval x v) (pow x (suc k)) (eval x u))
          (trans (cong₂ _⊕_
            (cong (eval x v ⊕_)
              (trans (cong (eval x C.p ⊗ eval x u ⊕_)
                (cong (_⊗ eval x v) (sym (binomialEval (suc k) x))))
                (h x)))
            (cong (eval x C.p ⊗_) (sym (evalScale x (negR 1ℚ) u))))
            (cong (_⊕ eval x C.p ⊗ eval x (neg u))
              (sym (trans (evalAdd x v (1ℚ ∷ []))
                (cong (eval x v ⊕_) (constantEval x 1ℚ))))))))

  differenceInverse : ∀ k → suc k ≤ n → Σ C.Reduced (λ w →
    C._≈_ (C.mulR w (P.rootPowerR (suc k))) (C.addR w C.oneR))
  differenceInverse k le with differenceWitness k le
  ... | v , h = C.reduce v , R.unique
    (C.mulR (C.reduce v) (P.rootPowerR (suc k)))
    (C.addR (C.reduce v) C.oneR)
    (Q.trans~ (Q.sym~ (Q.reduction (mul (C.coefficients (C.reduce v))
      (C.coefficients (P.rootPowerR (suc k))))))
      (Q.trans~ (Q.sym~ (Q.mul~ (Q.reduction v) (powerWitness (suc k))))
        (Q.trans~ h
          (Q.trans~ (Q.add~ (Q.reduction v) (Q.reduction (1ℚ ∷ [])))
            (Q.reduction (add (C.coefficients (C.reduce v))
              (C.coefficients C.oneR)))))))

  rootPowerAdd : ∀ i j → C._≈_
    (P.rootPowerR (i + j)) (C.mulR (P.rootPowerR i) (P.rootPowerR j))
  rootPowerAdd i j = R.unique (P.rootPowerR (i + j))
    (C.mulR (P.rootPowerR i) (P.rootPowerR j))
    (Q.trans~ (Q.sym~ (powerWitness (i + j)))
      (Q.trans~ (Q.fromEvaluation (rawPower (i + j))
        (mul (rawPower i) (rawPower j)) identity)
        (Q.trans~ (Q.mul~ (powerWitness i) (powerWitness j))
          (Q.reduction (mul (C.coefficients (P.rootPowerR i))
            (C.coefficients (P.rootPowerR j)))))))
    where
      identity : ∀ x → eval x (rawPower (i + j)) ≡ eval x (mul (rawPower i) (rawPower j))
      identity x = trans (rawPowerEval (i + j) x)
        (trans (powAdd x i j) (sym (trans (evalMul x (rawPower i) (rawPower j))
          (cong₂ _⊗_ (rawPowerEval i x) (rawPowerEval j x)))))

-- Evaluate the literal folded producer, keeping the original modulus
-- operation and finite sum order. This is the source polynomial used
-- by the recovered positive-root Gauss theorem.
foldedSum : Nat → Nat → ℚ → ℚ
foldedSum m zero x = 0ℚ
foldedSum m (suc a) x = foldedSum m a x ⊕
  pow x (DM._%_ (a * a) (suc m) {{nonZero}})

foldedSumEval : ∀ m a x → eval x (gaussFolded (suc m) a) ≡ foldedSum m a x
foldedSumEval m zero x = refl
foldedSumEval m (suc a) x =
  trans (evalAdd x (gaussFolded (suc m) a)
    (rawPower (DM._%_ (a * a) (suc m) {{nonZero}})))
    (cong₂ _⊕_ (foldedSumEval m a x)
      (rawPowerEval (DM._%_ (a * a) (suc m) {{nonZero}}) x))

foldedInputEval : ∀ n x → eval x (normalizationFoldedInput n) ≡
  (1ℚ ⊕ negR 1ℚ ⊗ pow x (suc n)) ⊗ foldedSum (fourIndex n) (2 * suc n) x
foldedInputEval n x = trans (evalMul x
  (add (1ℚ ∷ []) (neg (rawPower (suc n))))
  (gaussFolded (fourOrder n) (2 * suc n)))
  (cong₂ _⊗_
    (trans (evalAdd x (1ℚ ∷ []) (neg (rawPower (suc n))))
      (cong₂ _⊕_ (constantEval x 1ℚ)
        (trans (evalScale x (negR 1ℚ) (rawPower (suc n)))
          (cong (negR 1ℚ ⊗_) (rawPowerEval (suc n) x)))))
    (foldedSumEval (fourIndex n) (2 * suc n) x))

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

  -- Literal source-to-alpha conservation receipt. A mathematical
  -- interpreter can consume this equation on the actual coefficients,
  -- without taking a supplied alpha or changing the normalization.
  alphaReceipt : Σ Poly (λ q → ∀ x →
    eval x (normalizationFoldedInput n) ≡
      denominator ⊗ eval x (C.coefficients alphaR) ⊕ eval x C.p ⊗ eval x q)
  alphaReceipt with O.Q.reduction (normalizationFoldedInput n) |
    O.Q.reduction (scale inverseDenominator (C.coefficients foldedR))
  ... | u , hu | v , hv = add u (scale denominator v) , λ x →
    trans (hu x)
      (trans (cong (_⊕ eval x C.p ⊗ eval x u)
        (trans (recover x) (cong (denominator ⊗_) (hv x))))
        (trans (solve 5 (λ d a p u v →
          d :* (a :+ p :* v) :+ p :* u :=
          d :* a :+ p :* (u :+ d :* v)) refl
          denominator (eval x (C.coefficients alphaR)) (eval x C.p)
          (eval x u) (eval x v))
          (cong (denominator ⊗ eval x (C.coefficients alphaR) ⊕_)
            (cong (eval x C.p ⊗_)
              (sym (trans (evalAdd x u (scale denominator v))
                (cong (eval x u ⊕_) (evalScale x denominator v))))))))
    where
      inverseProduct : denominator ⊗ inverseDenominator ≡ 1ℚ
      inverseProduct = trans (RP.*-comm denominator inverseDenominator)
        (RP.*-inverseˡ denominator {{Rat.≢-nonZero denominatorNonzero}})

      recover : ∀ x → eval x (C.coefficients foldedR) ≡
        denominator ⊗ eval x (scale inverseDenominator (C.coefficients foldedR))
      recover x = sym (trans (cong (denominator ⊗_)
        (evalScale x inverseDenominator (C.coefficients foldedR)))
        (trans (sym (RP.*-assoc denominator inverseDenominator _))
          (trans (cong (_⊗ eval x (C.coefficients foldedR)) inverseProduct)
            (RP.*-identityˡ _))))

  forwardPhase : Nat → Nat → C.Reduced
  forwardPhase i j = P.rootPowerR (4 * (i * j))

  forwardPhaseExact : ∀ i j → Arithmetic.rootPower C.p (4 * (i * j)) ≡
    just (C.coefficients (forwardPhase i j))
  forwardPhaseExact i j = P.rootPowerExact (4 * (i * j))

  -- Remaining R2/R3: nontriviality and faithful positive root, alpha square,
  -- conjugation and norm interpretation, and original event receiver.
