module DASHI.Foundations.BishopPiDecimalNetworkBoundaryExact where

-- PR #1560 Network.Observation / ClosedRegion donor, on a different
-- unmerged branch. Literal original Bishop windows, not another real.
-- JMD/meta-introspector architecture, DASHI typed reconstruction and
-- classical interval order / invariant induction separately attributed.
-- Source-written, no kernel claim.
open import Agda.Builtin.Nat using (Nat)
open import Data.Nat.Base using (_≤_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥)
open import Relation.Nullary using (yes; no)
import Data.Nat.Properties as NP
import Data.Rational.Unnormalised as Q
import Data.Rational.Unnormalised.Properties as QP
import Real as R
import DASHI.Foundations.BishopChudnovskyNativeRealExact as Native
import DASHI.Foundations.BishopChudnovskyWindowNestingExact as W
import DASHI.Foundations.BishopPiDecimalReceiptApartnessTotalityExact as A
import DASHI.Foundations.BishopPiDecimalSingleBoundaryTotalityExact as Single

data Observation (q : Q.ℚᵘ) (k : Nat) : Set where
  above : q Q.< Native.L k → Observation q k
  below : Native.U k Q.< q → Observation q k
  unresolved : (q Q.< Native.L k → ⊥) →
    (Native.U k Q.< q → ⊥) → Observation q k

observe : ∀ q k → Observation q k
observe q k with q QP.<? Native.L k
... | yes lo = above lo
... | no lo with Native.U k QP.<? q
...   | yes hi = below hi
...   | no hi = unresolved lo hi

exclusive : ∀ q k → q Q.< Native.L k → Native.U k Q.< q → ⊥
exclusive q k lo hi =
  QP.<-irrefl QP.≃-refl (QP.<-trans
    (QP.<-≤-trans lo (W.windowOrdered k)) hi)

aboveClosed : ∀ q k j → k ≤ j → q Q.< Native.L k → q Q.< Native.L j
aboveClosed q k j le lo =
  QP.<-≤-trans lo (W.windowLowerMono (NP.≤⇒≤′ le))

belowClosed : ∀ q k j → k ≤ j → Native.U k Q.< q → Native.U j Q.< q
belowClosed q k j le hi =
  QP.≤-<-trans (W.windowUpperAnti (NP.≤⇒≤′ le)) hi

fromResolved : ∀ q k → A.Avoid q k → Observation q k
fromResolved q k (inj₁ lo) = above lo
fromResolved q k (inj₂ hi) = below hi

eventualResolution : ∀ q → R._≄_ (R._⋆ q) Native.chudnovskyReal →
  Σ Nat (λ k → A.Avoid q k × (∀ j → k ≤ j → A.Avoid q j))
eventualResolution q apart with A.avoidFromApartness q apart
... | k , witness = k , witness , λ j le → A.avoidLater q k j le witness

totalReceipts : A.DecimalApartness → ∀ L → A.PaddedReceipt L
totalReceipts = Single.paddedSingleBoundary
