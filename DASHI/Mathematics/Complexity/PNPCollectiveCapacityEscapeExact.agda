{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPCollectiveCapacityEscapeExact where

open import DASHI.Core.Prelude using
  (Nat; zero; suc; _+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans;
   +-mono-≤; +-assoc; +-comm; List; []; _∷_; _≡_; refl;
   sym; trans; cong; subst; ⊥)

-- Johl Brown / DASHI, ChatGPT-assisted. Nonnegative integer combinations
-- of guarded original demands and original row capacity. Classical weak
-- linear-programming duality; no priority or general complexity claim.
-- Original incidence, source clause validity and guard admission are the
-- caller's checked premises, not consequences of fractional feasibility.

weight : {A : Set} → (A → Nat) → List A → Nat
weight f [] = zero
weight f (x ∷ xs) = f x + weight f xs

shuffle : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
shuffle a b c d =
  trans (+-assoc a b (c + d))
    (trans (cong (λ t → a + t) (sym (+-assoc b c d)))
      (trans (cong (λ t → a + (t + d)) (+-comm b c))
        (trans (cong (λ t → a + t) (+-assoc c b d))
          (sym (+-assoc a c (b + d))))))

-- Summation preserves the checked, original column-wise inequality.
weightBound : {A : Set} (xs : List A) (p c d : A → Nat) →
  ((x : A) → p x ≤ c x + d x) →
  weight p xs ≤ weight c xs + weight d xs
weightBound [] p c d local = z≤n
weightBound (x ∷ xs) p c d local =
  subst (λ rhs → p x + weight p xs ≤ rhs)
    (shuffle (c x) (d x) (weight c xs) (weight d xs))
    (+-mono-≤ (local x) (weightBound xs p c d local))

cancelLeft : (b : Nat) {a c : Nat} → b + a ≤ b + c → a ≤ c
cancelLeft zero h = h
cancelLeft (suc b) (s≤s h) = cancelLeft b h

-- demandPaid: every activated requirement paid by the chosen columns.
-- capacity: those same chosen original columns use each row at most once.
-- local: the independently checked payment ≤ price + deficit inequality.
-- gap: the integer demand weight exceeds the total row price by delta.
collectiveEscape : {A : Set} (xs : List A) (p c d : A → Nat)
  (B delta : Nat) →
  ((x : A) → p x ≤ c x + d x) →
  B + delta ≤ weight p xs → weight c xs ≤ B →
  delta ≤ weight d xs
collectiveEscape xs p c d B delta local demandPaid capacity =
  cancelLeft B (≤-trans demandPaid
    (≤-trans (weightBound xs p c d local)
      (+-mono-≤ capacity ≤-refl)))

weightZero : {A : Set} (xs : List A) (d : A → Nat) →
  ((x : A) → d x ≡ zero) → weight d xs ≡ zero
weightZero [] d h = refl
weightZero (x ∷ xs) d h rewrite h x = weightZero xs d h

nonzeroNotZero : {g : Nat} → suc g ≤ zero → ⊥
nonzeroNotZero ()

-- The caller restricts the type of selected columns to its admitted live
-- bank. If all those columns have zero deficit, a strict gap refutes it.
liveRefusal : {A : Set} (xs : List A) (p c d : A → Nat)
  (B g : Nat) →
  ((x : A) → p x ≤ c x + d x) →
  B + suc g ≤ weight p xs → weight c xs ≤ B →
  ((x : A) → d x ≡ zero) → ⊥
liveRefusal xs p c d B g local demandPaid capacity noEscape =
  nonzeroNotZero (subst (λ t → suc g ≤ t) (weightZero xs d noEscape)
    (collectiveEscape xs p c d B (suc g) local demandPaid capacity))

-- The weighted return strictly retains more information than a Boolean
-- escape when delta exceeds the weight of every single outside payment.
-- For a singleton selected outside section this is a constructive refutation.
singletonInsufficient : {A : Set} (x : A) (d : A → Nat) (delta : Nat) →
  (delta ≤ d x → ⊥) → delta ≤ weight d (x ∷ []) → ⊥
singletonInsufficient x d delta bad h = bad
  (subst (λ t → delta ≤ t) (plusZero (d x)) h)
  where
  plusZero : (a : Nat) → a + zero ≡ a
  plusZero zero = refl
  plusZero (suc a) = cong suc (plusZero a)
