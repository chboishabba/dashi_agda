module DASHI.ComputerScience.HyperfabricRepeatingMacroCertificateExact where

-- Reuse the actual partial whole-history and inductive closed region.
-- Classical periodic and translated tape recurrence; no total decider.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Relation.Nullary using (yes; no)
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as H
import DASHI.ComputerScience.HyperfabricNetworkDecidabilityExact as D

module Repeating (S : Set) (advance : S → Maybe S) where
  module P = H.Partial S advance
  module N = D.Network (Maybe S) P.liftStep

  -- Frames indexed by repetition and phase. An admitted translated ray
  -- supplies these laws using literal tape locality and ray equality.
  -- The finite runtime ray checker is separate from that formal weld.
  record Macro (seed : S) (last : Nat) : Set where
    field
      frame : Nat → Nat → S
      starts : frame zero zero ≡ seed
      inside : (k i : Nat) → i < last →
        advance (frame k i) ≡ just (frame k (suc i))
      wrap : (k : Nat) →
        advance (frame k last) ≡ just (frame (suc k) zero)

  excludes : ∀ {seed last} → Macro seed last → P.Halts seed → ⊥
  excludes {seed} {last} m (n , eq) =
    N.regionExcludesTarget closed n (trans (N.atOrbit (just seed) n) eq)
    where
    open Macro m

    R : Maybe S → Set
    R x = Σ Nat (λ k → Σ Nat (λ i → i ≤ last ×
      (x ≡ just (frame k i))))

    next : (x : Maybe S) → R x → R (P.liftStep x)
    next .(just (frame k i)) (k , (i , (le , refl))) with suc i ≤? last
    ... | yes lt = k , (suc i , (lt , inside k i lt))
    ... | no notlt with ≤-antisym le (≤-pred (≰⇒> notlt))
    ...   | refl = suc k , (zero , (z≤n , wrap k))

    miss : (x : Maybe S) → R x → x ≡ nothing → ⊥
    miss .(just (frame k i)) (k , (i , (le , refl))) ()

    closed : N.ClosedRegion (λ x → x ≡ nothing) (just seed)
    closed = record
      { region = R
      ; initial = zero , (zero , (z≤n , cong just (sym starts)))
      ; closed = next
      ; excludes = miss }

  live : ∀ {seed last} → Macro seed last → P.Diverges seed
  live m = P.noHaltImpliesDivergence (excludes m)


  -- A source table with an enabled nonhalting instruction for every
  -- actual configuration supplies this constructor without tape history.
  totalLive : ((x : S) → Σ S (λ y → advance x ≡ just y)) →
    (seed : S) → P.Diverges seed
  totalLive total seed zero = seed , refl
  totalLive total seed (suc n) with totalLive total seed n
  ... | x , atX with total x
  ...   | y , atY = y , trans (cong P.liftStep atX) atY
