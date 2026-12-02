module DASHI.Algebra.Quantum.ShorGeneralCyclotomicCanonicalCarrierExact where

-- Cut49: total reduced-list operations for ANY monic modulus,
-- derived from the original divide loop. This is not yet a field
-- or a proof of the cyclotomic construction's global totality.
open import DASHI.Core.Prelude
open import Data.List.Base using (length; replicate; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as RP
open import Relation.Nullary using (yes; no)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicDivisionProofExact

Canonical : Poly → Set
Canonical xs = trim xs ≡ xs

trimIdempotent : ∀ xs → Canonical (trim xs)
trimIdempotent [] = refl
trimIdempotent (a ∷ as) with RP._≟_ a 0ℚ
... | yes _ = trimIdempotent as
... | no _ = refl

canonicalAdd : ∀ a b → Canonical (add a b)
canonicalAdd a b = trimIdempotent (zipAdd
  (replicate (length b ∸ length a) 0ℚ ++ a)
  (replicate (length a ∸ length b) 0ℚ ++ b))

loopCanonical : ∀ fuel p q r d → Canonical q → Canonical r →
  divideLoop fuel p q r ≡ just d →
  Canonical (Division.quotient d) × Canonical (Division.remainder d)
loopCanonical fuel p q [] .(division q []) cq cr refl = cq , refl
loopCanonical fuel p q r@(a ∷ as) d cq cr h with length r <? length p
... | yes _ with h
...   | refl = cq , cr
loopCanonical fuel p q r@(a ∷ as) d cq cr h | no _ with fuel
... | zero = ⊥-elim (impossible h)
  where
    impossible : nothing ≡ just d → ⊥
    impossible ()
... | suc f =
  let k = length r ∸ length p
      t = shift (a ∷ []) k
      delta = neg (shift (scale a p) k)
  in loopCanonical f p (add q t) (add r delta) d
      (canonicalAdd q t) (canonicalAdd r delta) h

module ReducedMonic (ps : Poly) where
  module D = Monic ps
  p = D.p

  record Reduced : Set where
    constructor reduced
    field
      coefficients : Poly
      canonical : Canonical coefficients
      bounded : length coefficients < length p
  open Reduced public

  -- Use the original loop and proof of its actual fuel sufficiency.
  receipt : (r : Poly) → Σ Reduced (λ v →
    remainder p r ≡ just (coefficients v))
  receipt r with D.totalBounded (suc (length r)) [] (trim r)
    (≤-trans (trimLength r) (n≤1+n (length r)))
  ... | d , h , small with loopCanonical (suc (length r)) p []
      (trim r) d refl (trimIdempotent r) h
  ...   | cq , cr = reduced (Division.remainder d) cr small , lift h
    where
      lift : ∀ {d'} → divideLoop (suc (length r)) p [] (trim r) ≡ just d' →
        remainder p r ≡ just (Division.remainder d')
      lift eq rewrite D.trimMonic with RP._≟_ 1ℚ 1ℚ
      ... | yes _ rewrite eq = refl
      ... | no neq = ⊥-elim (neq refl)

  reduce : Poly → Reduced
  reduce r = fst (receipt r)

  reduceExact : ∀ r → remainder p r ≡ just (coefficients (reduce r))
  reduceExact r = snd (receipt r)

  zeroR oneR rootR : Reduced
  zeroR = reduce []
  oneR = reduce (1ℚ ∷ [])
  rootR = reduce (1ℚ ∷ 0ℚ ∷ [])

  addR mulR : Reduced → Reduced → Reduced
  addR a b = reduce (add (coefficients a) (coefficients b))
  mulR a b = reduce (mul (coefficients a) (coefficients b))

  -- Equality of the computational coordinates is deliberately separate
  -- from equality of proof-carrying records. The ring laws still need
  -- native canonical-remainder uniqueness and congruence.
  _≈_ : Reduced → Reduced → Set
  a ≈ b = coefficients a ≡ coefficients b

  addExact : ∀ a b → Arithmetic.addP p (coefficients a) (coefficients b)
    ≡ just (coefficients (addR a b))
  addExact a b = reduceExact (add (coefficients a) (coefficients b))

  mulExact : ∀ a b → Arithmetic.mulP p (coefficients a) (coefficients b)
    ≡ just (coefficients (mulR a b))
  mulExact a b = reduceExact (mul (coefficients a) (coefficients b))


  -- A canonical small representative is a fixed point of the literal
  -- original reduction, not just an abstract remainder class.
  loopSmall : ∀ fuel r → length r < length p →
    divideLoop fuel p [] r ≡ just (division [] r)
  loopSmall fuel [] small = refl
  loopSmall fuel r@(a ∷ as) small with length r <? length p
  ... | yes _ = refl
  ... | no neq = ⊥-elim (neq small)

  remainderFixed : ∀ v →
    remainder p (coefficients v) ≡ just (coefficients v)
  remainderFixed v rewrite D.trimMonic with RP._≟_ 1ℚ 1ℚ
  ... | no neq = ⊥-elim (neq refl)
  ... | yes _ rewrite canonical v |
      loopSmall (suc (length (coefficients v))) (coefficients v) (bounded v) = refl

  justInjective : ∀ {x y : Poly} → just x ≡ just y → x ≡ y
  justInjective refl = refl

  reduceFixed : ∀ v → reduce (coefficients v) ≈ v
  reduceFixed v = justInjective
    (trans (sym (reduceExact (coefficients v))) (remainderFixed v))

  reduceIdempotent : ∀ xs →
    reduce (coefficients (reduce xs)) ≈ reduce xs
  reduceIdempotent xs = reduceFixed (reduce xs)
