module DASHI.Foundations.BishopPiDecimalSignedBlockExact where

-- Contiguous source interval composition; original decimal count,
-- signed discrepancy and network checkpoint owners. No new real.
-- Research direction: indexed signed hyperfabric, JMD architecture
-- separately attributed; classical finite additivity / triangle bound.
-- Source-written; no kernel claim or asymptotic estimate.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Nat.Base using (_≤_; _<_; _^_; z≤n)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (subst; sym; cong)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Core.FiniteProjectedKernelDiscrepancyExact as Gap
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as N
import DASHI.Foundations.BishopPiDecimalNetworkNormalityExact as Network
import DASHI.Foundations.BishopPiDecimalMovingOrbitEndpointExact as Moving

-- The offset and length are retained. Window starts, not digit chunks:
-- a word may cross the block boundary without disappearing.
blockCount : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat
blockCount p m w M zero = zero
blockCount p m w M (suc t) =
  blockCount p m w M t + N.indicator (N.window p m (M + t)) w

countAppend : ∀ p m w M t →
  N.count p m w (M + t) ≡ N.count p m w M + blockCount p m w M t
countAppend p m w M zero rewrite NP.+-identityʳ M
  | NP.+-identityʳ (N.count p m w M) = refl
countAppend p m w M (suc t) rewrite NP.+-suc M t
  | N.countEnd p m w (M + t) | countAppend p m w M t =
  NP.+-assoc (N.count p m w M) (blockCount p m w M t)
    (N.indicator (N.window p m (M + t)) w)

blockConcat : ∀ p m w M t u →
  blockCount p m w M (t + u) ≡
    blockCount p m w M t + blockCount p m w (M + t) u
blockConcat p m w M t zero rewrite NP.+-identityʳ t
  | NP.+-identityʳ (blockCount p m w M t) = refl
blockConcat p m w M t (suc u) rewrite NP.+-suc t u
  | blockConcat p m w M t u | sym (NP.+-assoc M t u) =
  NP.+-assoc (blockCount p m w M t) (blockCount p m w (M + t) u)
    (N.indicator (N.window p m ((M + t) + u)) w)

blockGap : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat
blockGap p m w M t = Gap.natAbsDiff ((10 ^ m) * blockCount p m w M t) t

-- Both count and reference mass stay available; abs is only readout.
blockGapMerge : ∀ p m w M t u →
  blockGap p m w M (t + u) ≤
    blockGap p m w M t + blockGap p m w (M + t) u
blockGapMerge p m w M t u rewrite blockConcat p m w M t u =
  let B = 10 ^ m
      c = blockCount p m w M t
      d = blockCount p m w (M + t) u
      eq : B * (c + d) ≡ B * c + B * d
      eq = solve 3 (λ b c d → b :* (c :+ d) := b :* c :+ b :* d) refl B c d
  in subst (λ a → Gap.natAbsDiff a (t + u) ≤
      blockGap p m w M t + blockGap p m w (M + t) u) (sym eq)
      (Network.gapAdd (B * c) t (B * d) u _ _ NP.≤-refl NP.≤-refl)

appendBound : ∀ p m w M t →
  N.discrepancy p m w (M + t) ≤
    N.discrepancy p m w M + blockGap p m w M t
appendBound p m w M t rewrite countAppend p m w M t =
  let B = 10 ^ m
      c = N.count p m w M
      d = blockCount p m w M t
      eq : B * (c + d) ≡ B * c + B * d
      eq = solve 3 (λ b c d → b :* (c :+ d) := b :* c :+ b :* d) refl B c d
  in subst (λ a → Gap.natAbsDiff a (M + t) ≤
      N.discrepancy p m w M + blockGap p m w M t) (sym eq)
      (Network.gapAdd (B * c) M (B * d) t _ _ NP.≤-refl NP.≤-refl)

-- Ordered block lengths generate a disjoint cover by construction.
-- Every block readout consumes the SAME literal prefix family.
total : List Nat → Nat
total [] = zero
total (t ∷ ts) = t + total ts

budget : (Nat → Nat) → Nat → Nat → Nat → List Nat → Nat
budget p m w M [] = zero
budget p m w M (t ∷ ts) =
  blockGap p m w M t + budget p m w (M + t) ts

partitionBound : ∀ p m w M ts →
  N.discrepancy p m w (M + total ts) ≤
    N.discrepancy p m w M + budget p m w M ts
partitionBound p m w M [] rewrite NP.+-identityʳ M
  | NP.+-identityʳ (N.discrepancy p m w M) = NP.≤-refl
partitionBound p m w M (t ∷ ts) =
  let D = N.discrepancy p m w M
      G = blockGap p m w M t
      E = budget p m w (M + t) ts
      h : N.discrepancy p m w ((M + t) + total ts) ≤ (D + G) + E
      h = NP.≤-trans (partitionBound p m w (M + t) ts)
        (NP.+-mono-≤ (appendBound p m w M t) NP.≤-refl)
  in subst (λ n → N.discrepancy p m w n ≤ D + (G + E))
      (NP.+-assoc M t (total ts))
      (subst (N.discrepancy p m w ((M + t) + total ts) ≤_)
        (NP.+-assoc D G E) h)

zeroBound : ∀ p m w ts →
  N.discrepancy p m w (total ts) ≤ budget p m w zero ts
zeroBound p m w ts with partitionBound p m w zero ts
... | h rewrite NP.*-zeroʳ (10 ^ m) = h

-- A checkpoint may be paid by a partition of actual source starts;
-- the cancellation budget must be supplied, not assumed from symmetry.
PartitionAt : (Nat → Nat) → Nat → Nat → Nat → Nat → Set
PartitionAt p m w q n =
  Σ (List Nat) (λ ts → Σ Nat (λ t →
    (suc n ≡ total ts + t) ×
    ((2 * suc q * budget p m w zero ts ≤ total ts) ×
     (2 * suc q * ((10 ^ m + 1) * t) ≤ total ts))))

partitionToCover : ∀ p m w q n → PartitionAt p m w q n →
  Network.CoverAt p m w q n
partitionToCover p m w q n (ts , t , eq , h , j) =
  total ts , t , eq ,
    NP.≤-trans (NP.*-mono-≤ NP.≤-refl (zeroBound p m w ts)) h , j

fromPartitions : ∀ p →
  (∀ m w → w < 10 ^ m → ∀ q →
    Σ Nat (λ cutoff → ∀ n → cutoff ≤ n → PartitionAt p m w q n)) →
  N.DecimalNormal p
fromPartitions p pay = Network.fromCheckpoints p cover
  where
  cover : Network.CheckpointCover p
  cover m w valid q with pay m w valid q
  ... | cutoff , witness = cutoff , λ n le →
    partitionToCover p m w q n (witness n le)

-- No replacement digit generator. Specialize to the original receipt
-- family and reuse its already-written moving-orbit BIDI.
movingFromPartitions : ∀ f →
  (∀ m w → w < 10 ^ m → ∀ q →
    Σ Nat (λ cutoff → ∀ n → cutoff ≤ n →
      PartitionAt (N.CertifiedPrefixes.prefix (Moving.certified f)) m w q n)) →
  Moving.MovingOrbitNormal f
movingFromPartitions f pay = Moving.backward f (fromPartitions _ pay)
