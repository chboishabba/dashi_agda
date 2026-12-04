module DASHI.Algebra.Quantum.ShorNativeFamilyIndexWeldExact where

-- Native side of the dense family representation. Keep the original
-- divisibility test and predecessor-table ordering. The mathematical
-- existence of a native coefficient family is still a premise.
open import DASHI.Core.Prelude
open import Data.List.Base using (length; replicate; _++_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Data.Maybe.Base using (just; nothing)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicCanonicalCarrierExact using (ReducedMonic)
import Data.Rational.Properties as RP
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact
open import DASHI.Algebra.Quantum.ShorRationalPolynomialExtensionalityExact using (constantEval)
open import DASHI.Algebra.Quantum.ShorNativeMonicFactorReceiptExact

-- Zero-based indices into tails. Order and filter are literally those
-- of familyTable (k contains the polynomial of order k+1).
selected : Nat → Nat → List Nat
selected n zero = []
selected n (suc k) with divides (suc k) n
... | true = k ∷ selected n k
... | false = selected n k

selectedEval : (Nat → Poly) → List Nat → ℚ → ℚ
selectedEval tails [] x = 1ℚ
selectedEval tails (k ∷ ks) x =
  eval x (1ℚ ∷ tails k) ⊗ selectedEval tails ks x

factorSelected : ∀ tails n k x →
  factorProduct n (familyTable tails k) x ≡ selectedEval tails (selected n k) x
factorSelected tails n zero x = refl
factorSelected tails n (suc k) x with divides (suc k) n
... | false = factorSelected tails n k x
... | true = cong (eval x (1ℚ ∷ tails k) ⊗_) (factorSelected tails n k x)

xnEval : ∀ n x → eval x (xnMinusOne (suc n)) ≡ pow x (suc n) ⊕ negR 1ℚ
xnEval n x =
  trans (cong₂ _⊕_
    (trans (cong (λ k → 1ℚ ⊗ pow x k)
      (trans (padLength n (negR 1ℚ ∷ [])) (trans (+-suc n zero) (cong suc (+-identityʳ n)))))
      (RP.*-identityˡ (pow x (suc n))))
    (trans (evalPad x n (negR 1ℚ ∷ [])) (constantEval x (negR 1ℚ)))) refl

-- The exact remaining all-order theorem is a single equation on
-- native rational lists and literal selected indices.
SelectedFamilyLaw : (Nat → Poly) → Set
SelectedFamilyLaw tails = ∀ n x →
  pow x (suc n) ⊕ negR 1ℚ ≡
    selectedEval tails (selected (suc n) n) x ⊗ eval x (1ℚ ∷ tails n)

fromSelectedFamily : ∀ tails → SelectedFamilyLaw tails → NativeFactorizationFamily
fromSelectedFamily tails h = record
  { tails = tails
  ; factorization = λ n x →
    trans (xnEval n x) (trans (h n x)
      (cong (_⊗ eval x (1ℚ ∷ tails n)) (sym (factorSelected tails (suc n) n x))))
  }


-- Once the literal all-order native family is inhabited, the existing
-- total monic remainder producer discharges this normalization path.
-- No extra refusal-totality or supplied remainder premise is needed.
module FoldedNormalization (tails : Nat → Poly)
                           (law : SelectedFamilyLaw tails) where
  module B = Build (fromSelectedFamily tails law)

  foldedTotal : ∀ n → Σ Poly (λ r →
    normalizationNumeratorFolded (suc n) ≡ just (r , 2 * suc n))
  foldedTotal n = R.coefficients (R.reduce (normalizationFoldedInput n)) , exact
    where
      module R = ReducedMonic (tails (fourIndex n))
      exact : normalizationNumeratorFolded (suc n) ≡
        just (R.coefficients (R.reduce (normalizationFoldedInput n)) , 2 * suc n)
      exact rewrite B.cyclotomicExact (fourIndex n) |
                    R.reduceExact (normalizationFoldedInput n) = refl


-- Whole-system closure: extract exact finite recurrence evidence from
-- the ORIGINAL successful build, without assuming the global family.
-- Each node owns its previous table, actual division receipt and the
-- all-rational evaluation identity of that very step.
data BuiltThrough : Nat → Table → Set where
  builtZero : BuiltThrough zero []
  builtNext : ∀ {n prev phi} → BuiltThrough n prev →
    removeProperDivisors (suc n) prev (xnMinusOne (suc n)) ≡ just phi →
    (∀ x → factorProduct (suc n) prev x ⊗ eval x phi ≡
      eval x (xnMinusOne (suc n))) →
    BuiltThrough (suc n) ((suc n , phi) ∷ prev)

buildTrace : ∀ n t → build n ≡ just t → BuiltThrough n t
buildTrace zero .[] refl = builtZero
buildTrace (suc n) t h with build n in prevEq
... | nothing = ⊥-elim (impossible h)
  where
    impossible : nothing ≡ just t → ⊥
    impossible ()
... | just prev with removeProperDivisors (suc n) prev (xnMinusOne (suc n)) in stepEq
...   | nothing = ⊥-elim (impossible h)
  where
    impossible : nothing ≡ just t → ⊥
    impossible ()
...   | just phi with h
...     | refl = builtNext (buildTrace n prev prevEq) stepEq
          (properDivisorConservation (suc n) prev (xnMinusOne (suc n)) phi stepEq)

traceBuild : ∀ {n t} → BuiltThrough n t → build n ≡ just t
traceBuild builtZero = refl
traceBuild (builtNext prev stepEq conserved) rewrite traceBuild prev | stepEq = refl

-- This finite receipt is a two-way replay, NOT a proof that build n
-- succeeds for every n. SelectedFamilyLaw remains the all-order debt.
