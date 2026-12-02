module DASHI.Algebra.Quantum.ShorGeneralCyclotomicQuotientCongruenceExact where

-- Quotient relation with an explicit polynomial witness. This is a
-- native setoid-level weld for the actual Cut49 reduced-list operations.
-- It does NOT reflect relation equality to literal list equality, or
-- establish irreducibility, field inversion or primitive roots.
open import DASHI.Core.Prelude
import Data.Maybe.Base as Maybe
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as RP
open import Data.Rational.Tactic.RingSolver using (solve)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicCanonicalCarrierExact

reflRing : ∀ a p → a ≡ a ⊕ p ⊗ 0ℚ
reflRing a p = solve (a ∷ p ∷ [])

symRing : ∀ b p q → b ≡ (b ⊕ p ⊗ q) ⊕ p ⊗ (negR 1ℚ ⊗ q)
symRing b p q = solve (b ∷ p ∷ q ∷ [])

transRing : ∀ c p q s → (c ⊕ p ⊗ s) ⊕ p ⊗ q ≡ c ⊕ p ⊗ (q ⊕ s)
transRing c p q s = solve (c ∷ p ∷ q ∷ s ∷ [])

plusRing : ∀ b d p q s → (b ⊕ p ⊗ q) ⊕ (d ⊕ p ⊗ s)
  ≡ (b ⊕ d) ⊕ p ⊗ (q ⊕ s)
plusRing b d p q s = solve (b ∷ d ∷ p ∷ q ∷ s ∷ [])

-- Use the unmodified second input c in the witness q*c + b*s.
-- This avoids multiplying two residual corrections separately.
productRing : ∀ b d p q s →
  (b ⊕ p ⊗ q) ⊗ (d ⊕ p ⊗ s) ≡
  b ⊗ d ⊕ p ⊗ (q ⊗ (d ⊕ p ⊗ s) ⊕ b ⊗ s)
productRing b d p q s = solve (b ∷ d ∷ p ∷ q ∷ s ∷ [])

module Quotient (ps : Poly) where
  module C = ReducedMonic ps
  module V = VerifiedMonic ps
  p = C.p

  infix 4 _~_
  _~_ : Poly → Poly → Set
  a ~ b = Σ Poly (λ q → ∀ x →
    eval x a ≡ eval x b ⊕ eval x p ⊗ eval x q)

  fromEvaluation : ∀ a b → (∀ x → eval x a ≡ eval x b) → a ~ b
  fromEvaluation a b h = [] , λ x →
    trans (h x) (reflRing (eval x b) (eval x p))

  refl~ : ∀ a → a ~ a
  refl~ a = fromEvaluation a a (λ x → refl)

  sym~ : ∀ {a b} → a ~ b → b ~ a
  sym~ {a} {b} (q , h) = neg q , λ x →
    trans (symRing (eval x b) (eval x p) (eval x q))
      (cong₂ _⊕_ (sym (h x))
        (cong (eval x p ⊗_) (sym (evalScale x (negR 1ℚ) q))))

  trans~ : ∀ {a b c} → a ~ b → b ~ c → a ~ c
  trans~ {a} {b} {c} (q , h) (s , j) = add q s , λ x →
    trans (h x)
      (trans (cong (_⊕ eval x p ⊗ eval x q) (j x))
        (trans (transRing (eval x c) (eval x p) (eval x q) (eval x s))
          (cong (λ t → eval x c ⊕ eval x p ⊗ t) (sym (evalAdd x q s)))))

  add~ : ∀ {a b c d} → a ~ b → c ~ d → add a c ~ add b d
  add~ {a} {b} {c} {d} (q , h) (s , j) = add q s , λ x →
    trans (evalAdd x a c)
      (trans (cong₂ _⊕_ (h x) (j x))
        (trans (plusRing (eval x b) (eval x d) (eval x p) (eval x q) (eval x s))
          (cong₂ _⊕_ (sym (evalAdd x b d))
            (cong (eval x p ⊗_) (sym (evalAdd x q s))))))

  mul~ : ∀ {a b c d} → a ~ b → c ~ d → mul a c ~ mul b d
  mul~ {a} {b} {c} {d} (q , h) (s , j) =
    add (mul q c) (mul b s) , λ x →
      trans (evalMul x a c)
        (trans (cong₂ _⊗_ (h x) (j x))
          (trans (productRing (eval x b) (eval x d) (eval x p) (eval x q) (eval x s))
            (cong₂ _⊕_ (sym (evalMul x b d))
              (cong (eval x p ⊗_)
                (trans (cong₂ _⊕_
                  (cong (eval x q ⊗_) (sym (j x))) refl)
                  (trans (cong₂ _⊕_ (sym (evalMul x q c)) (sym (evalMul x b s)))
                    (sym (evalAdd x (mul q c) (mul b s))))))))))

  -- Every actual successful reduction returns a representative in the
  -- same relation class, with the actual quotient as its witness.
  reduction : ∀ a → a ~ C.coefficients (C.reduce a)
  reduction a with V.verified a
  ... | d , h , small , conserved =
    Division.quotient d , λ x →
      trans (sym (conserved x))
        (trans (RP.+-comm (eval x p ⊗ eval x (Division.quotient d))
          (eval x (Division.remainder d)))
          (cong (_⊕ eval x p ⊗ eval x (Division.quotient d)) (cong (eval x) same)))
    where
      computed : remainder p a ≡ Maybe.just (Division.remainder d)
      computed rewrite h = refl

      same : Division.remainder d ≡ C.coefficients (C.reduce a)
      same = C.justInjective (trans (sym computed) (C.reduceExact a))

  infix 4 _≋_
  _≋_ : C.Reduced → C.Reduced → Set
  a ≋ b = C.coefficients a ~ C.coefficients b

  reducedAdd~ : ∀ {a b c d} → a ≋ b → c ≋ d →
    C.addR a c ≋ C.addR b d
  reducedAdd~ {a} {b} {c} {d} h j =
    trans~ (sym~ (reduction (add (C.coefficients a) (C.coefficients c))))
      (trans~ (add~ h j) (reduction (add (C.coefficients b) (C.coefficients d))))

  reducedMul~ : ∀ {a b c d} → a ≋ b → c ≋ d →
    C.mulR a c ≋ C.mulR b d
  reducedMul~ {a} {b} {c} {d} h j =
    trans~ (sym~ (reduction (mul (C.coefficients a) (C.coefficients c))))
      (trans~ (mul~ h j) (reduction (mul (C.coefficients b) (C.coefficients d))))

  -- Canonical list equality implies setoid equality. The converse is
  -- the outstanding native degree/no-nonzero-small-multiple theorem.
  coordinateImplies : ∀ {a b} → C._≈_ a b → a ≋ b
  coordinateImplies {a} {b} eq =
    fromEvaluation (C.coefficients a) (C.coefficients b) (λ x → cong (eval x) eq)

  representativeUnique : Set
  representativeUnique = ∀ (a b : C.Reduced) → a ≋ b → C._≈_ a b

  module Reflect (unique : representativeUnique) where
    reduceCongruent : ∀ {a b} → a ~ b →
      C._≈_ (C.reduce a) (C.reduce b)
    reduceCongruent {a} {b} h = unique (C.reduce a) (C.reduce b)
      (trans~ (sym~ (reduction a)) (trans~ h (reduction b)))
