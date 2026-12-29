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
open import DASHI.Algebra.Quantum.ShorRationalPolynomialDegreeExact using (trimNonzero)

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


traceMonic : ∀ {n t} → BuiltThrough n t → MonicTable t
traceMonic builtZero = emptyTable
traceMonic (builtNext {n} {prev} {phi} old stepEq conserved)
  with removeMonic (suc n) prev (replicate n 0ℚ ++ (negR 1ℚ ∷ [])) phi
    (traceMonic old) stepEq
... | ps , refl = monicEntry (suc n) ps prev (traceMonic old)

traceHead : ∀ {n t} → BuiltThrough (suc n) t →
  Σ Poly (λ ps → cyclotomic (suc n) ≡ just (1ℚ ∷ ps))
traceHead (builtNext {n} {prev} {phi} old stepEq conserved)
  with removeMonic (suc n) prev (replicate n 0ℚ ++ (negR 1ℚ ∷ [])) phi
    (traceMonic old) stepEq
... | ps , refl rewrite traceBuild old | stepEq = ps , refl

headBuild : ∀ n prev p → build n ≡ just prev →
  cyclotomic (suc n) ≡ just p → build (suc n) ≡ just ((suc n , p) ∷ prev)
headBuild n prev p h c rewrite h
  with removeProperDivisors (suc n) prev (xnMinusOne (suc n))
... | nothing = ⊥-elim (impossible c)
  where
    impossible : nothing ≡ just p → ⊥
    impossible ()
... | just q with c
...   | refl = refl

buildStep : ∀ n prev p → build n ≡ just prev →
  build (suc n) ≡ just ((suc n , p) ∷ prev) →
  removeProperDivisors (suc n) prev (xnMinusOne (suc n)) ≡ just p
buildStep n prev p h b rewrite h
  with removeProperDivisors (suc n) prev (xnMinusOne (suc n))
... | nothing = ⊥-elim (impossible b)
  where
    impossible : nothing ≡ just ((suc n , p) ∷ prev) → ⊥
    impossible ()
... | just q with b
...   | refl = refl

-- Totality of the literal native algorithm is enough; no independent
-- monicity, indexing or all-x evaluation family must be supplied.
BuildTotal : Set
BuildTotal = ∀ n → Σ Table (λ t → build n ≡ just t)

module FromTotal (total : BuildTotal) where
  headReceipt : ∀ n → Σ Poly (λ ps → cyclotomic (suc n) ≡ just (1ℚ ∷ ps))
  headReceipt n with total (suc n)
  ... | t , h = traceHead (buildTrace (suc n) t h)

  tails : Nat → Poly
  tails n = fst (headReceipt n)

  headExact : ∀ n → cyclotomic (suc n) ≡ just (1ℚ ∷ tails n)
  headExact n = snd (headReceipt n)

  tableExact : ∀ n → build n ≡ just (familyTable tails n)
  tableExact zero = refl
  tableExact (suc n) = headBuild n (familyTable tails n) (1ℚ ∷ tails n)
    (tableExact n) (headExact n)

  stepExact : ∀ n → removeProperDivisors (suc n) (familyTable tails n)
    (xnMinusOne (suc n)) ≡ just (1ℚ ∷ tails n)
  stepExact n = buildStep n (familyTable tails n) (1ℚ ∷ tails n)
    (tableExact n) (tableExact (suc n))

  law : SelectedFamilyLaw tails
  law n x = trans (sym (xnEval n x))
    (trans (sym (properDivisorConservation (suc n) (familyTable tails n)
      (xnMinusOne (suc n)) (1ℚ ∷ tails n) (stepExact n) x))
      (cong (_⊗ eval x (1ℚ ∷ tails n)) (factorSelected tails (suc n) n x)))

-- Exact equivalence with the ORIGINAL all-order family debt.
totalFamily : BuildTotal → Σ (Nat → Poly) SelectedFamilyLaw
totalFamily t = T.tails , T.law
  where module T = FromTotal t

familyTotal : Σ (Nat → Poly) SelectedFamilyLaw → BuildTotal
familyTotal (tails , law) n = familyTable tails n , B.buildExact n
  where module B = Build (fromSelectedFamily tails law)

-- The shortest remaining mathematical payment is just the proper
-- product divisibility at each already-successful predecessor table.
-- It does not assume that the requested division itself succeeds.
ProductTotal : Set
ProductTotal = ∀ n prev → BuiltThrough n prev →
  Σ Poly (λ q → ∀ x → eval x (xnMinusOne (suc n)) ≡
    factorProduct (suc n) prev x ⊗ eval x q)

productTotalBuild : ProductTotal → BuildTotal
productTotalBuild pay zero = [] , refl
productTotalBuild pay (suc n) with productTotalBuild pay n
... | prev , h with pay n prev (buildTrace n prev h)
...   | q , equation = (suc n , trim q) ∷ prev , step
  where
    receipt : removeProperDivisors (suc n) prev (xnMinusOne (suc n)) ≡ just (trim q)
    receipt = consumeExact (suc n) prev (xnMinusOne (suc n)) q
      (traceMonic (buildTrace n prev h))
      (trimNonzero 1ℚ (replicate n 0ℚ ++ (negR 1ℚ ∷ [])) RP.1≢0) equation

    step : build (suc n) ≡ just ((suc n , trim q) ∷ prev)
    step rewrite h | receipt = refl
