{-# OPTIONS --safe #-}
module DASHI.Biology.SpectralMemoryCertifiedReplayExact where

open import DASHI.Core.Prelude
import DASHI.Biology.SpectralMemoryIncrementalCacheExact as Cache

-- Paper 9 prefix checkpoints / certified cuts; classical relational
-- induction and ordered margin arithmetic. DASHI cross-domain weld.
-- No floating-point or affordable-cut premise is manufactured.

module Replay (S Z U B : Set)
  (step : S → U → S) (approx : Z → U → Z)
  (advance : B → Z → U → B) (Within : S → Z → B → Set)
  (one : ∀ s z b u → Within s z b →
    Within (step s u) (approx z u) (advance b z u)) where

  source : S → List U → S
  source s [] = s
  source s (u ∷ us) = source (step s u) us

  coarse : Z → List U → Z
  coarse z [] = z
  coarse z (u ∷ us) = coarse (approx z u) us

  bound : B → Z → List U → B
  bound b z [] = b
  bound b z (u ∷ us) = bound (advance b z u) (approx z u) us

  sound : ∀ s z b us → Within s z b →
    Within (source s us) (coarse z us) (bound b z us)
  sound s z b [] w = w
  sound s z b (u ∷ us) w =
    sound (step s u) (approx z u) (advance b z u) us (one s z b u w)

  -- Cold coordinates do not recover a discarded recurrent history.
  -- Reopening requires a source checkpoint at the same initial revision.
  resume : ∀ {s t} → s ≡ t → (us : List U) →
    source s us ≡ source t us
  resume refl us = refl

-- Literal order certificate. Scores can be shifted by a common
-- nonnegative offset. If winner's lower bound exceeds challenger's
-- upper bound, the underlying fine scores have that strict order.
marginSound : ∀ {lo hi x y : Nat} →
  lo ≤ x → y ≤ hi → hi < lo → y < x
marginSound lx yh hl = ≤-trans (≤-trans (s≤s yh) hl) lx

-- Every competitor must be covered; a one-pair witness is not argmax.
allMargins : ∀ {I : Set} {lo x : Nat} {hi y : I → Nat} →
  lo ≤ x → ((i : I) → y i ≤ hi i) →
  ((i : I) → hi i < lo) → (i : I) → y i < x
allMargins lx yh gap i = marginSound lx (yh i) (gap i)

-- A compiler may reuse unchanged restrictions, not just matching shape.
cacheReuse : {P S K : Set} (c : Cache.CacheContract P S K) (p : P) →
  Cache.CacheContract.restrict c (Cache.CacheContract.before c) p ≡
  Cache.CacheContract.restrict c (Cache.CacheContract.after c) p →
  Cache.CacheContract.oldCache c p ≡ Cache.CacheContract.newCache c p
cacheReuse = Cache.unchangedPair
