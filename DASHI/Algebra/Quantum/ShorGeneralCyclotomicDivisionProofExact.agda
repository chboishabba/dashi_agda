module DASHI.Algebra.Quantum.ShorGeneralCyclotomicDivisionProofExact where

-- Termination of the actual Cut46 monic division, not of a second
-- polynomial algorithm. Coefficient semantics are a separate theorem.
open import DASHI.Core.Prelude
open import Data.List.Base using (length; replicate; _++_)
import Data.List.Properties as LP
open import Data.Maybe.Base using (just)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Base as Rat
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; :-_; con; _:=_)
open import Relation.Nullary using (yes; no)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact

trimLength : ∀ xs → length (trim xs) ≤ length xs
trimLength [] = z≤n
trimLength (x ∷ xs) with RP._≟_ x 0ℚ
... | yes _ = ≤-trans (trimLength xs) (n≤1+n (length xs))
... | no _ = ≤-refl

scaleLength : ∀ a xs → length (scale a xs) ≡ length xs
scaleLength a [] = refl
scaleLength a (x ∷ xs) = cong suc (scaleLength a xs)

shiftLength : ∀ xs k → length (shift xs k) ≡ length xs + k
shiftLength xs k = trans (LP.length-++ xs {ys = replicate k 0ℚ})
  (cong (length xs +_) (LP.length-replicate k))

zipLength : ∀ xs ys → length xs ≡ length ys →
  length (zipAdd xs ys) ≡ length xs
zipLength [] [] eq = refl
zipLength [] (_ ∷ _) ()
zipLength (_ ∷ _) [] ()
zipLength (x ∷ xs) (y ∷ ys) eq =
  cong suc (zipLength xs ys (suc-injective eq))

addAligned : ∀ xs ys → length xs ≡ length ys →
  add xs ys ≡ trim (zipAdd xs ys)
addAligned xs ys eq rewrite eq | n∸n≡0 (length ys) = refl

cancelCoefficient : ∀ a → Rat._+_ a (Rat._*_ (Rat.- 1ℚ) (Rat._*_ a 1ℚ)) ≡ 0ℚ
cancelCoefficient a = solve 1 (λ a → a :+ (con (Rat.- 1ℚ) :* (a :* con 1ℚ)) := con 0ℚ) refl a

trimZero : ∀ xs → trim (0ℚ ∷ xs) ≡ trim xs
trimZero xs with RP._≟_ 0ℚ 0ℚ
... | yes _ = refl
... | no neq = ⊥-elim (neq refl)

module Monic (ps : Poly) where
  p : Poly
  p = 1ℚ ∷ ps

  kFor : Poly → Nat
  kFor r = length r ∸ length p

  residual : Poly → Poly
  residual [] = []
  residual r@(a ∷ as) = add r (neg (shift (scale a p) (kFor r)))

  tail : ℚ → Nat → Poly
  tail a k = neg (shift (scale a ps) k)

  tailLength : ∀ a k → length (tail a k) ≡ length ps + k
  tailLength a k = trans (scaleLength (Rat.- 1ℚ) (shift (scale a ps) k))
    (trans (shiftLength (scale a ps) k) (cong (_+ k) (scaleLength a ps)))

  tailFits : ∀ a as → length p ≤ length (a ∷ as) →
    length (tail a (kFor (a ∷ as))) ≡ length as
  tailFits a as (s≤s le) =
    trans (tailLength a (length as ∸ length ps))
      (trans (+-comm (length ps) (length as ∸ length ps)) (m∸n+n≡m le))

  residualTail : ∀ a as (le : length p ≤ length (a ∷ as)) →
    residual (a ∷ as) ≡ trim (zipAdd as (tail a (kFor (a ∷ as))))
  residualTail a as le =
    trans (addAligned (a ∷ as) (neg (shift (scale a p) (kFor (a ∷ as))))
      (cong suc (sym (tailFits a as le))))
      (trans (cong (λ c → trim (c ∷ zipAdd as (tail a (kFor (a ∷ as)))))
        (cancelCoefficient a)) (trimZero _))

  descent : ∀ a as (le : length p ≤ length (a ∷ as)) →
    length (residual (a ∷ as)) < length (a ∷ as)
  descent a as le = s≤s
    (subst (_≤ length as) (sym (cong length (residualTail a as le)))
      (≤-trans (trimLength (zipAdd as (tail a (kFor (a ∷ as)))))
        (≤-reflexive (zipLength as _ (sym (tailFits a as le))))))

  totalLoop : ∀ fuel q r → length r ≤ fuel →
    Σ Division (λ d → divideLoop fuel p q r ≡ just d)
  totalLoop fuel q [] le = division q [] , refl
  totalLoop zero q (a ∷ as) ()
  totalLoop (suc fuel) q r@(a ∷ as) (s≤s le) with length r <? length p
  ... | yes _ = division q r , refl
  ... | no notShort =
    totalLoop fuel (add q (shift (a ∷ []) (kFor r))) (residual r)
      (≤-trans (predBound (descent a as (≮⇒≥ notShort))) le)
    where
      predBound : ∀ {m n} → m < suc n → m ≤ n
      predBound (s≤s h) = h

  totalMonic : ∀ r →
    Σ Division (λ d → divideLoop (suc (length r)) p [] (trim r) ≡ just d)
  totalMonic r = totalLoop (suc (length r)) [] (trim r)
    (≤-trans (trimLength r) (n≤1+n (length r)))

  -- Refine the very same run with a remainder-length certificate.
  totalBounded : ∀ fuel q r → length r ≤ fuel →
    Σ Division (λ d → (divideLoop fuel p q r ≡ just d) ×
      (length (Division.remainder d) < length p))
  totalBounded fuel q [] le = division q [] , refl , s≤s z≤n
  totalBounded zero q (a ∷ as) ()
  totalBounded (suc fuel) q r@(a ∷ as) (s≤s le) with length r <? length p
  ... | yes short = division q r , refl , short
  ... | no notShort =
    totalBounded fuel (add q (shift (a ∷ []) (kFor r))) (residual r)
      (≤-trans (predBound (descent a as (≮⇒≥ notShort))) le)
    where
      predBound : ∀ {m n} → m < suc n → m ≤ n
      predBound (s≤s h) = h

  trimMonic : trim p ≡ p
  trimMonic with RP._≟_ 1ℚ 0ℚ
  ... | yes ()
  ... | no _ = refl

  divideTotal : ∀ r →
    Σ Division (λ d → (divide p r ≡ just d) ×
      (length (Division.remainder d) < length p))
  divideTotal r rewrite trimMonic with RP._≟_ 1ℚ 1ℚ
  ... | yes _ = totalBounded (suc (length r)) [] (trim r)
      (≤-trans (trimLength r) (n≤1+n (length r)))
  ... | no neq = ⊥-elim (neq refl)

  remainderTotal : ∀ r → Σ Poly (λ s →
    (remainder p r ≡ just s) × (length s < length p))
  remainderTotal r with divideTotal r
  ... | d , eq , small rewrite eq = Division.remainder d , refl , small
