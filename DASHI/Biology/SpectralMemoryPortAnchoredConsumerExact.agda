{-# OPTIONS --safe #-}
module DASHI.Biology.SpectralMemoryPortAnchoredConsumerExact where

open import DASHI.Core.Prelude

-- Classical self-adjoint projection / constrained POD. The actual
-- consumer span must be inhabited; a Fourier rechart does not pay it.
module Anchor (X R I : Set)
  (pair : X → X → R)
  (project : X → X)
  (selfAdjoint : ∀ x y → pair x (project y) ≡ pair (project x) y)
  (port : I → X)
  (fixedPort : ∀ i → project (port i) ≡ port i) where

  read : I → X → R
  read i x = pair (port i) x

  portPreserved : ∀ i x → read i (project x) ≡ read i x
  portPreserved i x =
    trans (selfAdjoint (port i) x) (cong (λ p → pair p x) (fixedPort i))

-- Finite nonnegative coordinate error ledger. Signed local residual
-- is evaluated before taking its magnitude. This lemma pays the sum
-- only after the actual scalar product magnitude bounds are supplied.
data Terms : List (Nat × Nat) → List Nat → Set where
  empty : Terms [] []
  keep : ∀ {a e v as vs} → v ≤ a * e → Terms as vs →
    Terms ((a , e) ∷ as) (v ∷ vs)

weighted : List (Nat × Nat) → Nat
weighted [] = zero
weighted ((a , e) ∷ xs) = a * e + weighted xs

total : List Nat → Nat
total [] = zero
total (v ∷ vs) = v + total vs

weightedSound : ∀ {as vs} → Terms as vs → total vs ≤ weighted as
weightedSound empty = ≤-refl
weightedSound (keep p rest) = +-mono-≤ p (weightedSound rest)

-- Local exact-real comparison is still a separate premise of the
-- existing SpectralMemoryCertifiedReplayExact.Replay.sound induction.
-- No proof of numerical tanh or source-reduction adequacy follows
-- merely from the coordinate ledger.
