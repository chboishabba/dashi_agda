module DASHI.ComputerScience.HyperfabricCryptidsAggregateAuthorityExact where

-- DASHI integration, Johl Brown direction 2026-12-02.
-- External Shunia/Cryptids and Johnston (2022) attribution retained.
-- A finite analytic authority must not promote a universal claim.
open import DASHI.Core.Prelude
open import Relation.Nullary using (yes; no)
import DASHI.ComputerScience.HyperfabricCryptidsArithmeticExact as A
import DASHI.ComputerScience.HyperfabricCryptidsRangeCertificateExact as R

SafeAt : (Nat → Nat) → (Nat → Nat) → Nat → Set
SafeAt q prod n = A.RHThreshold n (q n) (prod n) → ⊥

record AggregateAuthority (q prod : Nat → Nat) (lo hi : Nat) : Set where
  field
    bound : (n : Nat) → lo ≤ n → n ≤ hi → SafeAt q prod n

asRange : ∀ {q prod lo hi} → AggregateAuthority q prod lo hi →
  R.RangeCertificate lo hi q prod
asRange a = record { exclude = AggregateAuthority.bound a }

data Status (q prod : Nat → Nat) (n : Nat) : Set where
  excluded : SafeAt q prod n → Status q prod n
  unresolved : Status q prod n

observe : ∀ {q prod lo hi} → AggregateAuthority q prod lo hi →
  (n : Nat) → Status q prod n
observe {lo = lo} {hi = hi} a n with lo ≤? n | n ≤? hi
... | yes l | yes h = excluded (AggregateAuthority.bound a n l h)
... | no _ | _ = unresolved
... | yes _ | no _ = unresolved

-- Concatenate adjacent proof-bearing intervals, without an extrapolation.
joinRanges : ∀ {q prod a b c} →
  R.RangeCertificate a b q prod →
  R.RangeCertificate (suc b) c q prod →
  R.RangeCertificate a c q prod
joinRanges {q} {prod} {a} {b} {c} l r = record { exclude = at }
  where
  at : (n : Nat) → a ≤ n → n ≤ c → SafeAt q prod n
  at n low high with suc b ≤? n
  ... | yes h = R.RangeCertificate.exclude r n h high
  ... | no h = R.RangeCertificate.exclude l n low (≤-pred (≰⇒> h))
