{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBoundaryRefusalFactorExact where

open import DASHI.Core.Prelude using
  (Σ; _,_; _×_; _⊎_; inj₁; inj₂; ⊥)

-- DASHI / Johl Brown, ChatGPT-assisted. Conditional original-region
-- refusal with optional boundary rows. The source completeness map is
-- an explicit argument, not a solver axiom. A completed exact-cover
-- continuation must pay a required row by an original compatible column,
-- and after that payment must supply a continuation of the child state.

module Receiver {State Row Column : Set}
  (Good : State → Set)
  (Required : State → Row → Set)
  (Payer : State → Row → Column → Set)
  (Blocked : Column → Set)
  (advance : State → Column → State)
  (split : ∀ {s r} → Good s → Required s r →
    Σ Column (λ j → Payer s r j ×
      ((Blocked j → ⊥) × Good (advance s j)))) where

  -- Factor: each compatible original payer is blocked OR has a completed
  -- child refusal. A blocked child may be justified by ANY boundary row.
  -- The dependent branch map must cover all original compatible payers.
  data Refusal (s : State) : Set where
    node : (r : Row) → Required s r →
      ((j : Column) → Payer s r j →
        Blocked j ⊎ Refusal (advance s j)) → Refusal s

  reject : ∀ {s} → Refusal s → Good s → ⊥
  reject (node r need branches) good with split good need
  ... | j , (payer , (notBlocked , child)) with branches j payer
  ...   | inj₁ blocked = notBlocked blocked
  ...   | inj₂ failed = reject failed child

  -- A leaf is a complete support failure, not an exhausted resource cap.
  leaf : ∀ {s} (r : Row) → Required s r →
    ((j : Column) → Payer s r j → Blocked j) → Refusal s
  leaf r need block = node r need (λ j p → inj₁ (block j p))

  -- Scope-local transport: a boundary predicate produces a refutation
  -- under this actual source whenever it holds. The predicate can be
  -- a signed cylinder or the stronger factored proof condition.
  transported : ∀ {s} {Boundary : Set} →
    (Boundary → Refusal s) → Good s → Boundary → ⊥
  transported proof good b = reject (proof b) good
