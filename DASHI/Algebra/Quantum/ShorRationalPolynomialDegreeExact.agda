module DASHI.Algebra.Quantum.ShorRationalPolynomialDegreeExact where

-- Degree geometry on the actual native list operations.
open import DASHI.Core.Prelude
open import Data.List.Base using (length; replicate; _++_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as RP
open import Relation.Nullary using (yes; no)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicDivisionProofExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicCanonicalCarrierExact
open import DASHI.Algebra.Quantum.ShorRationalPolynomialExtensionalityExact
open import DASHI.Algebra.Quantum.ShorReducedMonicPowerReceiptExact using (canonicalHead)
import DASHI.Algebra.Quantum.ShorGeneralCyclotomicQuotientCongruenceExact as Q

trimNonzero : ∀ a as → ¬ (a ≡ 0ℚ) → trim (a ∷ as) ≡ a ∷ as
trimNonzero a as ne with RP._≟_ a 0ℚ
... | yes e = ⊥-elim (ne e)
... | no _ = refl

addBound : ∀ as bs n → length as ≤ n → length bs ≤ n →
  length (add as bs) ≤ n
addBound as bs n ha hb =
  ≤-trans (trimLength (zipAdd pa pb))
    (≤-trans (≤-reflexive (zipLength pa pb (padsEqual as bs))) padBound)
  where
    pa = replicate (length bs ∸ length as) 0ℚ ++ as
    pb = replicate (length as ∸ length bs) 0ℚ ++ bs

    padBound : length pa ≤ n
    padBound with ≤-total (length as) (length bs)
    ... | inj₁ le = subst (_≤ n)
      (sym (trans (padLength _ as) (m∸n+n≡m le))) hb
    ... | inj₂ le = subst (_≤ n)
      (sym (trans (padLength _ as)
        (cong (_+ length as) (m≤n⇒m∸n≡0 le)))) ha

-- A shorter addend cannot cancel the nonzero leading coordinate.
addShort : ∀ a as bs → ¬ (a ≡ 0ℚ) → length bs < length (a ∷ as) →
  Σ Poly (λ cs → (add (a ∷ as) bs ≡ a ∷ cs) × (length cs ≡ length as))
addShort a as bs ne short with length (a ∷ as) ∸ length bs in hd
... | zero = ⊥-elim (<⇒≱ short (m∸n≡0⇒m≤n hd))
... | suc k = zipAdd as pad , headEq , zipLength as pad (sym padEq)
  where
    pad = replicate k 0ℚ ++ bs

    padEq : length pad ≡ length as
    padEq = trans (padLength k bs)
      (suc-injective (trans (cong (_+ length bs) (sym hd))
        (m∸n+n≡m (<⇒≤ short))))

    headEq : add (a ∷ as) bs ≡ a ∷ zipAdd as pad
    headEq rewrite m≤n⇒m∸n≡0 (<⇒≤ short) | hd | RP.+-identityʳ a =
      trimNonzero a (zipAdd as pad) ne

-- For nonempty as this is the ordinary degree upper bound; for the
-- empty list the bound is harmless. No normalization of bs assumed.
mulBound : ∀ as bs → length (mul as bs) ≤ pred (length as) + length bs
mulBound [] bs = z≤n
mulBound (a ∷ as) bs = addBound (shift (scale a bs) (length as)) (mul as bs)
  (length as + length bs) termBound tailBound
  where
    termBound : length (shift (scale a bs) (length as)) ≤ length as + length bs
    termBound = ≤-reflexive (trans (shiftLength (scale a bs) (length as))
      (trans (cong (_+ length as) (scaleLength a bs)) (+-comm (length bs) (length as))))

    tailBound : length (mul as bs) ≤ length as + length bs
    tailBound = ≤-trans (mulBound as bs) (+-monoˡ-≤ (length bs) (pred≤ (length as)))
      where
        pred≤ : ∀ n → pred n ≤ n
        pred≤ zero = z≤n
        pred≤ (suc n) = n≤1+n n

tailStrict : ∀ as b bs → length (mul as (b ∷ bs)) < length (b ∷ bs) + length as
tailStrict [] b bs rewrite +-identityʳ (length (b ∷ bs)) = s≤s z≤n
tailStrict (a ∷ as) b bs = subst (length (mul (a ∷ as) (b ∷ bs)) <_)
  (trans (cong suc (+-comm (length as) (length (b ∷ bs))))
    (sym (+-suc (length (b ∷ bs)) (length as))))
  (s≤s (mulBound (a ∷ as) (b ∷ bs)))

nonzeroProduct : ∀ a b → ¬ (a ≡ 0ℚ) → ¬ (b ≡ 0ℚ) → ¬ (a ⊗ b ≡ 0ℚ)
nonzeroProduct a b na nb h = nb (cancelZeroProduct a b na h)

mulLeading : ∀ a as b bs → ¬ (a ≡ 0ℚ) → ¬ (b ≡ 0ℚ) →
  Σ Poly (λ cs → (mul (a ∷ as) (b ∷ bs) ≡ (a ⊗ b) ∷ cs) ×
    (length cs ≡ length bs + length as))
mulLeading a as b bs na nb with addShort (a ⊗ b)
  (shift (scale a bs) (length as)) (mul as (b ∷ bs))
  (nonzeroProduct a b na nb)
  (subst (length (mul as (b ∷ bs)) <_)
    (sym (cong suc (trans (shiftLength (scale a bs) (length as))
      (cong (_+ length as) (scaleLength a bs))))) (tailStrict as b bs))
... | cs , eq , len = cs , eq ,
  trans len (trans (shiftLength (scale a bs) (length as))
    (cong (_+ length as) (scaleLength a bs)))
  where
    short : length (mul as (b ∷ bs)) <
      length ((a ⊗ b) ∷ shift (scale a bs) (length as))
    short = subst (length (mul as (b ∷ bs)) <_)
      (sym (cong suc (trans (shiftLength (scale a bs) (length as))
        (cong (_+ length as) (scaleLength a bs)))))
      (tailStrict as b bs)

-- This is the controlling native reflection theorem, in the original
-- Cut50 relation. It uses no Lean theorem as an Agda assumption.
module NativeReflect (ps : Poly) where
  module R = Q.Quotient ps
  module C = R.C

  equalCanonical : ∀ a b → Canonical a → Canonical b →
    (∀ x → eval x a ≡ eval x b) → a ≡ b
  equalCanonical a b ca cb h = trans (sym ca) (trans (evalExtensional a b h) cb)

  noSmallMultiple : ∀ (a b : C.Reduced) q →
    ¬ (q ≡ 0ℚ) → (qs : Poly) →
    (∀ x → eval x (C.coefficients a) ≡
      eval x (C.coefficients b) ⊕ eval x C.p ⊗ eval x (q ∷ qs)) → ⊥
  noSmallMultiple a b q nq qs h with mulLeading 1ℚ ps q qs RP.1≢0 nq
  ... | cs , prodEq , prodLen with addShort (1ℚ ⊗ q) cs (C.coefficients b)
    (nonzeroProduct 1ℚ q RP.1≢0 nq)
    (<-≤-trans (C.bounded b) (s≤s (subst (length ps ≤_) (sym prodLen)
      (m≤n+m (length ps) (length qs)))))
  ...   | ds , sumEq , sumLen = <⇒≱ (C.bounded a) aLarge
    where
      pLarge : length C.p ≤ length ((1ℚ ⊗ q) ∷ cs)
      pLarge = s≤s (subst (length ps ≤_) (sym prodLen) (m≤n+m (length ps) (length qs)))

      bShort : length (C.coefficients b) < length ((1ℚ ⊗ q) ∷ cs)
      bShort = <-≤-trans (C.bounded b) pLarge

      equalSum : C.coefficients a ≡ add ((1ℚ ⊗ q) ∷ cs) (C.coefficients b)
      equalSum = equalCanonical _ _ (C.canonical a) (canonicalAdd _ _) λ x →
        trans (h x)
          (trans (RP.+-comm (eval x (C.coefficients b)) (eval x C.p ⊗ eval x (q ∷ qs)))
            (trans (cong (_⊕ eval x (C.coefficients b))
              (trans (sym (evalMul x C.p (q ∷ qs))) (cong (eval x) prodEq)))
              (sym (evalAdd x ((1ℚ ⊗ q) ∷ cs) (C.coefficients b)))))

      aLarge : length C.p ≤ length (C.coefficients a)
      aLarge = subst (length C.p ≤_)
        (sym (cong length (trans equalSum sumEq)))
        (subst (length C.p ≤_) (cong suc (sym sumLen)) pLarge)

  unique : R.representativeUnique
  unique a b (q , h) with trim q in tq
  ... | [] = equalCanonical _ _ (C.canonical a) (C.canonical b) λ x →
    trans (h x)
      (trans (cong (λ z → eval x (C.coefficients b) ⊕ eval x C.p ⊗ z)
        (trans (sym (evalTrim x q)) (cong (eval x) tq)))
        (trans (cong (eval x (C.coefficients b) ⊕_) (RP.*-zeroʳ (eval x C.p)))
          (RP.+-identityʳ (eval x (C.coefficients b)))))
  ... | q0 ∷ qs = ⊥-elim (noSmallMultiple a b q0
    (canonicalHead q0 qs (subst Canonical tq (trimIdempotent q))) qs
    (λ x → trans (h x)
      (cong (λ z → eval x (C.coefficients b) ⊕ eval x C.p ⊗ z)
        (trans (sym (evalTrim x q)) (cong (eval x) tq)))))

  module Reflection = R.Reflect unique
