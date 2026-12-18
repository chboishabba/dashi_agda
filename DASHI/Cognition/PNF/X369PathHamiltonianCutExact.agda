{-# OPTIONS --safe #-}
module DASHI.Cognition.PNF.X369PathHamiltonianCutExact where

-- Nonperiodic source path, independent consumer incidence.
-- Donors: Base369Ternary27PathCubeSpectralBandsExact (not a torus),
-- BiFractal graph-port contraction (#1562), and X369SelectiveDebtCutExact.
-- Classical min-plus path DP and graph Laplacian / Potts action.
-- The energy is a proposal criterion, not permission to erase debt.
open import DASHI.Core.Prelude

module OrderedPath
  (Cost : Set)
  (zeroCost : Cost)
  (_⊕_ : Cost → Cost → Cost)
  (_≼_ : Cost → Cost → Set)
  (leTrans : ∀ {a b c} → (a ≼ b) → (b ≼ c) → (a ≼ c))
  (leChoice : (a b : Cost) → (a ≼ b) ⊎ (b ≼ a))
  (addRight : ∀ {a b} → (a ≼ b) → (d : Cost) → ((a ⊕ d) ≼ (b ⊕ d))) where

  -- Empty states are represented by an actual empty-bank witness,
  -- not by an arbitrary finite large sentinel.
  data Best {A : Set} (f : A → Cost) : Set where
    empty : (A → ⊥) → Best f
    attained : (a : A) → (∀ b → f a ≼ f b) → Best f

  shift : ∀ {A : Set} (f : A → Cost) (d : Cost) →
    Best f → Best (λ a → f a ⊕ d)
  shift f d (empty no) = empty no
  shift f d (attained a minimal) =
    attained a (λ b → addRight (minimal b) d)

  sumCost : ∀ {A B : Set} → (A → Cost) → (B → Cost) → A ⊎ B → Cost
  sumCost f g (inj₁ a) = f a
  sumCost f g (inj₂ b) = g b

  chooseBest : ∀ {A B : Set} (f : A → Cost) (g : B → Cost) →
    Best f → Best g → Best (sumCost f g)
  chooseBest f g (empty noA) (empty noB) =
    empty λ { (inj₁ a) → noA a ; (inj₂ b) → noB b }
  chooseBest f g (attained a pa) (empty noB) =
    attained (inj₁ a) λ { (inj₁ a′) → pa a′ ; (inj₂ b) → ⊥-elim (noB b) }
  chooseBest f g (empty noA) (attained b pb) =
    attained (inj₂ b) λ { (inj₁ a) → ⊥-elim (noA a) ; (inj₂ b′) → pb b′ }
  chooseBest f g (attained a pa) (attained b pb) with leChoice (f a) (g b)
  ... | inj₁ ab = attained (inj₁ a) λ
    { (inj₁ a′) → pa a′ ; (inj₂ b′) → leTrans ab (pb b′) }
  ... | inj₂ ba = attained (inj₂ b) λ
    { (inj₁ a′) → leTrans ba (pa a′) ; (inj₂ b′) → pb b′ }

  -- Bidirectional cost-preserving bank transport.
  transportBest : ∀ {A B : Set} (f : A → Cost) (g : B → Cost)
    (to : A → B) (back : B → A) →
    ((a : A) → g (to a) ≡ f a) →
    ((b : B) → f (back b) ≡ g b) →
    Best f → Best g
  transportBest f g to back sound complete (empty no) =
    empty (λ b → no (back b))
  transportBest f g to back sound complete (attained a minimal) =
    attained (to a) λ b →
      subst (λ x → x ≼ g b) (sym (sound a))
        (subst (λ x → f a ≼ x) (complete b) (minimal (back b)))

  record Cell : Set where
    constructor cell
    field debt price incoming : Cost
  open Cell

  crossing : Cost → Bool → Bool → Cost
  crossing j false false = zeroCost
  crossing j true true = zeroCost
  crossing j false true = j
  crossing j true false = j

  -- The path is stored newest-first. Every step refers to exactly the
  -- previous endpoint. No edge closes the end back to the beginning.
  data Path : List Cell → Bool → Nat → Set where
    first0 : (c : Cell) → Path (c ∷ []) false zero
    first1 : (c : Cell) → Path (c ∷ []) true (suc zero)
    next0 : ∀ {c cs b k} (v : Cell) →
      Path (c ∷ cs) b k → Path (v ∷ c ∷ cs) false k
    next1 : ∀ {c cs b k} (v : Cell) →
      Path (c ∷ cs) b k → Path (v ∷ c ∷ cs) true (suc k)

  action : ∀ {cs b k} → Path cs b k → Cost
  action (first0 c) = debt c
  action (first1 c) = price c
  action (next0 {b = b} v p) =
    (action p ⊕ crossing (incoming v) b false) ⊕ debt v
  action (next1 {b = b} v p) =
    (action p ⊕ crossing (incoming v) b true) ⊕ price v

  -- The count/endpoint fibre is exact in both directions.
  to0 : ∀ {c cs k} (v : Cell) →
    Path (c ∷ cs) false k ⊎ Path (c ∷ cs) true k →
    Path (v ∷ c ∷ cs) false k
  to0 v (inj₁ p) = next0 v p
  to0 v (inj₂ p) = next0 v p

  back0 : ∀ {v c cs k} → Path (v ∷ c ∷ cs) false k →
    Path (c ∷ cs) false k ⊎ Path (c ∷ cs) true k
  back0 (next0 {b = false} v p) = inj₁ p
  back0 (next0 {b = true} v p) = inj₂ p

  to1 : ∀ {c cs k} (v : Cell) →
    Path (c ∷ cs) false k ⊎ Path (c ∷ cs) true k →
    Path (v ∷ c ∷ cs) true (suc k)
  to1 v (inj₁ p) = next1 v p
  to1 v (inj₂ p) = next1 v p

  back1 : ∀ {v c cs k} → Path (v ∷ c ∷ cs) true (suc k) →
    Path (c ∷ cs) false k ⊎ Path (c ∷ cs) true k
  back1 (next1 {b = false} v p) = inj₁ p
  back1 (next1 {b = true} v p) = inj₂ p

  reopen0 : ∀ {c cs k} (v : Cell)
    (p : Path (c ∷ cs) false k ⊎ Path (c ∷ cs) true k) →
    back0 (to0 v p) ≡ p
  reopen0 v (inj₁ p) = refl
  reopen0 v (inj₂ p) = refl

  reopen1 : ∀ {c cs k} (v : Cell)
    (p : Path (c ∷ cs) false k ⊎ Path (c ∷ cs) true k) →
    back1 (to1 v p) ≡ p
  reopen1 v (inj₁ p) = refl
  reopen1 v (inj₂ p) = refl

  source0 : ∀ {v c cs k} (p : Path (v ∷ c ∷ cs) false k) →
    to0 v (back0 p) ≡ p
  source0 (next0 {b = false} v p) = refl
  source0 (next0 {b = true} v p) = refl

  source1 : ∀ {v c cs k} (p : Path (v ∷ c ∷ cs) true (suc k)) →
    to1 v (back1 p) ≡ p
  source1 (next1 {b = false} v p) = refl
  source1 (next1 {b = true} v p) = refl

  -- Min-plus extension of the two previous endpoint minima.
  -- For next0 the exact reopened count is retained; for next1
  -- it advances by one. Empty predecessor states remain empty.
  bestNext0 : ∀ {c cs k} (v : Cell) →
    Best (λ (p : Path (c ∷ cs) false k) → action p) →
    Best (λ (p : Path (c ∷ cs) true k) → action p) →
    Best (λ (p : Path (v ∷ c ∷ cs) false k) → action p)
  bestNext0 {c} {cs} {k} v a b =
    transportBest (sumCost left right) action (to0 v) back0
      (λ { (inj₁ p) → refl ; (inj₂ p) → refl })
      (λ { (next0 {b = false} _ p) → refl ; (next0 {b = true} _ p) → refl })
      (chooseBest left right
        (shift _ (debt v) (shift action zeroCost a))
        (shift _ (debt v) (shift action (incoming v) b)))
    where
      left : Path (c ∷ cs) false k → Cost
      left p = (action p ⊕ zeroCost) ⊕ debt v
      right : Path (c ∷ cs) true k → Cost
      right p = (action p ⊕ incoming v) ⊕ debt v

  bestNext1 : ∀ {c cs k} (v : Cell) →
    Best (λ (p : Path (c ∷ cs) false k) → action p) →
    Best (λ (p : Path (c ∷ cs) true k) → action p) →
    Best (λ (p : Path (v ∷ c ∷ cs) true (suc k)) → action p)
  bestNext1 {c} {cs} {k} v a b =
    transportBest (sumCost left right) action (to1 v) back1
      (λ { (inj₁ p) → refl ; (inj₂ p) → refl })
      (λ { (next1 {b = false} _ p) → refl ; (next1 {b = true} _ p) → refl })
      (chooseBest left right
        (shift _ (price v) (shift action (incoming v) a))
        (shift _ (price v) (shift action zeroCost b)))
    where
      left : Path (c ∷ cs) false k → Cost
      left p = (action p ⊕ incoming v) ⊕ price v
      right : Path (c ∷ cs) true k → Cost
      right p = (action p ⊕ zeroCost) ⊕ price v

-- The runtime uses the two-state recurrence with a finite count cap,
-- mandatory current endpoint (zero onsite price), and compares a
-- proposed path against the preexisting debt-paying cut. This module
-- proves each reachable transition preserves an attained minimum
-- under the stated ordered-cost laws, not FP32 optimizer exactness
-- or global feasibility. The analytic consumer bound and payment
-- witnesses remain in their existing independent owners.
