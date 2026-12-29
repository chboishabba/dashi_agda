module DASHI.Foundations.BishopPiDecimalNetworkNormalityExact where

-- Exact finite signed discrepancy envelope on original prefix consumer.
-- PR #1560 Network.ClosedRegion donor; classical invariant induction
-- and bounded-increment transport. No new digit sequence or oracle.
-- Source-written; no kernel claim.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_; _<_; _^_; z≤n; _≤′_; ≤′-refl; ≤′-step)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (subst; sym)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Core.FiniteProjectedKernelDiscrepancyExact as Gap
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as N
import DASHI.Foundations.BishopPiDecimalOrbitResidualExact as O
import DASHI.Foundations.BishopPiDecimalDeBruijnResetExact as Reset
import DASHI.Foundations.BishopPiDecimalMovingOrbitEndpointExact as Moving

indicatorBound : ∀ a b → N.indicator a b ≤ 1
indicatorBound a b with a == b
... | true = NP.≤-refl
... | false = z≤n

gapAdd : ∀ a b c d e f →
  Gap.natAbsDiff a b ≤ e → Gap.natAbsDiff c d ≤ f →
  Gap.natAbsDiff (a + c) (b + d) ≤ e + f
gapAdd a b c d e f ab cd =
  Reset.absDiffBound _ _ _
    (O.addLe a b c d e f
      (NP.≤-trans (proj₁ (O.gapDirected a b)) (NP.+-mono-≤ NP.≤-refl ab))
      (NP.≤-trans (proj₁ (O.gapDirected c d)) (NP.+-mono-≤ NP.≤-refl cd)))
    (O.addLe b a d c e f
      (NP.≤-trans (proj₂ (O.gapDirected a b)) (NP.+-mono-≤ NP.≤-refl ab))
      (NP.≤-trans (proj₂ (O.gapDirected c d)) (NP.+-mono-≤ NP.≤-refl cd)))

-- Conservative B+1 budget also covers depth zero.
localGap : ∀ B i → i ≤ 1 → Gap.natAbsDiff (B * i) 1 ≤ B + 1
localGap B i le = Reset.absDiffBound _ _ _
  (NP.≤-trans (NP.*-mono-≤ NP.≤-refl le)
    (NP.≤-trans (subst (λ v → B * 1 ≤ v) (NP.*-identityʳ B) NP.≤-refl)
      (NP.≤-trans (NP.m≤m+n B 1) (NP.m≤n+m (B + 1) 1))))
  (NP.≤-trans (NP.m≤n+m 1 B) (NP.m≤n+m (B + 1) (B * i)))

stepBound : ∀ p m w n →
  N.discrepancy p m w (suc n) ≤ N.discrepancy p m w n + (10 ^ m + 1)
stepBound p m w n rewrite N.countEnd p m w n =
  let B = 10 ^ m
      c = N.count p m w n
      i = N.indicator (N.window p m n) w
      eq : B * (c + i) ≡ B * c + B * i
      eq = solve 3 (λ b c i → b :* (c :+ i) := b :* c :+ b :* i) refl B c i
      end : n + 1 ≡ suc n
      end = solve 1 (λ n → n :+ con 1 := con 1 :+ n) refl n
  in subst (λ a → Gap.natAbsDiff a (suc n) ≤
      Gap.natAbsDiff (B * c) n + (B + 1)) (sym eq)
      (subst (λ j → Gap.natAbsDiff (B * c + B * i) j ≤
        Gap.natAbsDiff (B * c) n + (B + 1)) end
        (gapAdd (B * c) n (B * i) 1 _ _ NP.≤-refl
          (localGap B i (indicatorBound (N.window p m n) w))))

blockBound : ∀ p m w M t →
  N.discrepancy p m w (M + t) ≤
    N.discrepancy p m w M + (10 ^ m + 1) * t
blockBound p m w M zero rewrite NP.+-identityʳ M | NP.*-zeroʳ (10 ^ m + 1)
  | NP.+-identityʳ (N.discrepancy p m w M) = NP.≤-refl
blockBound p m w M (suc t) rewrite NP.+-suc M t =
  let B = 10 ^ m + 1
      D = N.discrepancy p m w M
      eq : (D + B * t) + B ≡ D + B * suc t
      eq = solve 3 (λ d b t → (d :+ b :* t) :+ b := d :+ b :* (t :+ con 1))
        refl D B t
  in NP.≤-trans (stepBound p m w (M + t))
      (subst (N.discrepancy p m w (M + t) + B ≤_) eq
        (NP.+-mono-≤ (blockBound p m w M t) NP.≤-refl))

-- Every sufficiently late horizon has a checkpoint and a short gap.
-- Both half-budgets are explicit obligations, not statistical premises.
CoverAt : (Nat → Nat) → Nat → Nat → Nat → Nat → Set
CoverAt p m w q n =
  Σ Nat (λ M → Σ Nat (λ t →
    (suc n ≡ M + t) ×
    ((2 * suc q * N.discrepancy p m w M ≤ M) ×
     (2 * suc q * ((10 ^ m + 1) * t) ≤ M))))

CheckpointCover : (Nat → Nat) → Set
CheckpointCover p = ∀ m w → w < 10 ^ m → ∀ q →
  Σ Nat (λ cutoff → ∀ n → cutoff ≤ n → CoverAt p m w q n)

checkpointBound : ∀ p m w q M t →
  2 * suc q * N.discrepancy p m w M ≤ M →
  2 * suc q * ((10 ^ m + 1) * t) ≤ M →
  suc q * N.discrepancy p m w (M + t) ≤ M + t
checkpointBound p m w q M t h j =
  let K = suc q
      D = N.discrepancy p m w (M + t)
      A = N.discrepancy p m w M
      E = (10 ^ m + 1) * t
      eq : (2 * K) * D ≡ 2 * (K * D)
      eq = solve 2 (λ k d → (con 2 :* k) :* d := con 2 :* (k :* d)) refl K D
      budget : 2 * (K * D) ≤ M + M
      budget = subst (_≤ M + M) eq
        (NP.≤-trans (O.scaleLe (2 * K) D A E (blockBound p m w M t))
          (NP.+-mono-≤ h j))
      twice : M + M ≡ 2 * M
      twice = solve 1 (λ a → a :+ a := con 2 :* a) refl M
  in NP.≤-trans
      (NP.*-cancelˡ-≤ 2 (subst (2 * (K * D) ≤_) twice budget))
      (NP.m≤m+n M t)

fromCheckpoints : ∀ p → CheckpointCover p → N.DecimalNormal p
fromCheckpoints p cover m w valid q with cover m w valid q
... | cutoff , pick = cutoff , λ n le → finish n (pick n le)
  where
  finish : ∀ n → CoverAt p m w q n →
    suc q * N.discrepancy p m w (suc n) ≤ suc n
  finish n (M , t , eq , h , j) =
    subst (λ v → suc q * N.discrepancy p m w v ≤ v) (sym eq)
      (checkpointBound p m w q M t h j)

record TailRegion (p : Nat → Nat) (m w q K : Nat) : Set₁ where
  field
    region : Nat → Set
    initial : region K
    closed : ∀ n → region n → region (suc n)
    safe : ∀ n → region n → suc q * N.discrepancy p m w (suc n) ≤ suc n

regionAt : ∀ {p m w q K} (r : TailRegion p m w q K) t →
  TailRegion.region r (K + t)
regionAt {K = K} r zero =
  subst (TailRegion.region r) (sym (NP.+-identityʳ K)) (TailRegion.initial r)
regionAt {K = K} r (suc t) =
  subst (TailRegion.region r) (sym (NP.+-suc K t))
    (TailRegion.closed r (K + t) (regionAt r t))

-- Direct horizon coverage from the same invariant, with no subtraction
-- and no need to import the divergent donor branch.
regionFromOrder : ∀ {p m w q K} (r : TailRegion p m w q K) n →
  K ≤ n → TailRegion.region r n
regionFromOrder {K = K} r n le = go (NP.≤⇒≤′ le)
  where
  go : ∀ {j} → K ≤′ j → TailRegion.region r j
  go ≤′-refl = TailRegion.initial r
  go (≤′-step h) = TailRegion.closed r _ (go h)

fromRegions : ∀ p →
  (∀ m w → w < 10 ^ m → ∀ q → Σ Nat (TailRegion p m w q)) →
  N.DecimalNormal p
fromRegions p regions m w valid q with regions m w valid q
... | K , r = K , λ n le → TailRegion.safe r n (regionFromOrder r n le)

movingFromCheckpoints : ∀ f →
  CheckpointCover (N.CertifiedPrefixes.prefix (Moving.certified f)) →
  Moving.MovingOrbitNormal f
movingFromCheckpoints f cover = Moving.backward f (fromCheckpoints _ cover)

movingFromRegions : ∀ f →
  (∀ m w → w < 10 ^ m → ∀ q →
    Σ Nat (TailRegion (N.CertifiedPrefixes.prefix (Moving.certified f)) m w q)) →
  Moving.MovingOrbitNormal f
movingFromRegions f regions = Moving.backward f (fromRegions _ regions)
