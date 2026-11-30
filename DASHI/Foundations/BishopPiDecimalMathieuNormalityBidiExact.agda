module DASHI.Foundations.BishopPiDecimalMathieuNormalityBidiExact where

-- Actual bounded orbit mass producer and quantitative reverse transport.
-- Source-written; kernel pending. No asymptotic estimate asserted.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.List.Base using (length)
open import Data.Nat.Base using (_^_; _≤_; _<_; _⊔_; z≤n; s≤s)
open import Data.Product using (_×_; Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
open import Relation.Nullary using (yes; no)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Core.FiniteProjectedKernelDiscrepancyExact as Gap
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as N
import DASHI.Foundations.BishopPiDecimalDeBruijnResetExact as Reset
import DASHI.Foundations.BishopPiDecimalOrbitResidualExact as O
import DASHI.Foundations.TernaryGolay.MathieuDecimalOrbitMassExact as M

gapShift : ∀ t a b → Gap.natAbsDiff (t + a) (t + b) ≡ Gap.natAbsDiff a b
gapShift zero a b = refl
gapShift (suc t) a b = gapShift t a b

gapScale : ∀ B a b → Gap.natAbsDiff (B * a) (B * b) ≡ B * Gap.natAbsDiff a b
gapScale B zero b rewrite NP.*-zeroʳ B = refl
gapScale B (suc a) zero rewrite NP.*-zeroʳ B = refl
gapScale B (suc a) (suc b)
  rewrite NP.*-suc B a | NP.*-suc B b
        | gapShift B (B * a) (B * b) = gapScale B a b

chainLe : ∀ a b c e f → a ≤ b + e → b ≤ c + f → a ≤ c + (e + f)
chainLe a b c e f l r =
  NP.≤-trans l
    (subst (b + e ≤_)
      (solve 3 (λ c e f → (c :+ f) :+ e := c :+ (e :+ f)) refl c e f)
      (NP.+-mono-≤ r NP.≤-refl))

maxGap : ∀ {B} → (Nat → Nat) → List (M.Bounded B) → Nat
maxGap d [] = zero
maxGap d (x ∷ xs) = d (proj₁ x) ⊔ maxGap d xs

-- Summing the two directed bounds retains the common reference mass.
sumBounds : ∀ {W} B N₀ (c : Nat → Nat) (xs : List (M.Bounded W)) e →
  maxGap (λ v → Gap.natAbsDiff (B * c v) N₀) xs ≤ e →
  (B * M.sumCounts c xs ≤ length xs * N₀ + length xs * e) ×
  (length xs * N₀ ≤ B * M.sumCounts c xs + length xs * e)
sumBounds B N₀ c [] e h rewrite NP.*-zeroʳ B = z≤n , z≤n
sumBounds B N₀ c ((v , valid) ∷ xs) e h =
  let
    d = Gap.natAbsDiff (B * c v) N₀
    z = maxGap (λ w → Gap.natAbsDiff (B * c w) N₀) xs
    dv = NP.≤-trans (NP.m≤m⊔n d z) h
    dz = NP.≤-trans (NP.m≤n⊔m d z) h
    u = proj₁ (O.gapDirected (B * c v) N₀)
    l = proj₂ (O.gapDirected (B * c v) N₀)
    headU = NP.≤-trans u (NP.+-mono-≤ NP.≤-refl dv)
    headL = NP.≤-trans l (NP.+-mono-≤ NP.≤-refl dv)
    tail = sumBounds B N₀ c xs e dz
    k = length xs
    C = M.sumCounts c xs
    distribute : B * (c v + C) ≡ B * c v + B * C
    distribute = solve 3 (λ B a b → B :* (a :+ b) := B :* a :+ B :* b)
      refl B (c v) C
  in
    subst (λ x → x ≤ (N₀ + k * N₀) + (e + k * e)) (sym distribute)
      (O.addLe (B * c v) N₀ (B * C) (k * N₀) e (k * e) headU (proj₁ tail))
    ,
    subst (λ x → N₀ + k * N₀ ≤ x + (e + k * e)) (sym distribute)
      (O.addLe N₀ (B * c v) (k * N₀) (B * C) e (k * e) headL (proj₂ tail))

-- The word is included as the head. With a common cell error e, the
-- between error is at most k*e and scaled within error at most 2*k*e.
reverseBound : ∀ {W} B N₀ (c : Nat → Nat) (w : M.Bounded W)
  (xs : List (M.Bounded W)) e →
  maxGap (λ v → Gap.natAbsDiff (B * c v) N₀) (w ∷ xs) ≤ e →
  B * O.withinGap (suc (length xs)) (c (proj₁ w)) (M.sumCounts c (w ∷ xs))
    + O.betweenGap B (suc (length xs)) (M.sumCounts c (w ∷ xs)) N₀
  ≤ (3 * suc (length xs)) * e
reverseBound B N₀ c w xs e h =
  let
    k = suc (length xs)
    C = M.sumCounts c (w ∷ xs)
    d = Gap.natAbsDiff (B * c (proj₁ w)) N₀
    dv = NP.≤-trans (NP.m≤m⊔n d (maxGap (λ v → Gap.natAbsDiff (B * c v) N₀) xs)) h
    sums = sumBounds B N₀ c (w ∷ xs) e h
    center = k * N₀
    x = B * (k * c (proj₁ w))
    y = B * C
    z = k * e
    swapScale : k * (B * c (proj₁ w)) ≡ x
    swapScale = solve 3 (λ k B c → k :* (B :* c) := B :* (k :* c))
      refl k B (c (proj₁ w))
    xU : x ≤ center + z
    xU = subst (_≤ (center + z)) swapScale
      (O.scaleLe k (B * c (proj₁ w)) N₀ e
        (NP.≤-trans (proj₁ (O.gapDirected (B * c (proj₁ w)) N₀))
          (NP.+-mono-≤ NP.≤-refl dv)))
    xL : center ≤ x + z
    xL = subst (λ t → center ≤ t + z) swapScale
      (O.scaleLe k N₀ (B * c (proj₁ w)) e
        (NP.≤-trans (proj₂ (O.gapDirected (B * c (proj₁ w)) N₀))
          (NP.+-mono-≤ NP.≤-refl dv)))
    within = Reset.absDiffBound x y (z + z)
      (chainLe x center y z z xU (proj₂ sums))
      (chainLe y center x z z (proj₁ sums) xL)
    between = Reset.absDiffBound y center z (proj₁ sums) (proj₂ sums)
    scaled = subst (_≤ (z + z))
      (gapScale B (k * c (proj₁ w)) C) within
  in subst (λ t → B * O.withinGap k (c (proj₁ w)) C +
        O.betweenGap B k C N₀ ≤ t)
      (solve 2 (λ k e → (k :* e :+ k :* e) :+ k :* e := (con 3 :* k) :* e)
        refl k e)
      (NP.+-mono-≤ scaled between)

scaleMaxBound : ∀ t a b n → t * a ≤ n → t * b ≤ n → t * (a ⊔ b) ≤ n
scaleMaxBound t a b n l r with a NP.≤? b
... | yes h rewrite NP.m≤n⇒m⊔n≡n h = r
... | no h rewrite NP.m≥n⇒m⊔n≡m (NP.<⇒≤ (NP.≰⇒> h)) = l

-- A single computable cutoff for the actual finite orbit, by summing
-- the finitely many individual cutoffs. No uniform-in-depth claim.
finiteCutoff : ∀ p m q (xs : List (M.Bounded (10 ^ m))) →
  N.DecimalNormal p →
  Σ Nat (λ cutoff → ∀ n → cutoff ≤ n →
    suc q * maxGap (λ v → N.discrepancy p m v (suc n)) xs ≤ suc n)
finiteCutoff p m q [] normal = zero , λ n le →
  subst (_≤ suc n) (sym (NP.*-zeroʳ (suc q))) z≤n
finiteCutoff p m q ((w , valid) ∷ xs) normal
  with normal m w valid q | finiteCutoff p m q xs normal
... | i , hi | j , hj = i + j , λ n le →
  scaleMaxBound (suc q) (N.discrepancy p m w (suc n))
    (maxGap (λ v → N.discrepancy p m v (suc n)) xs) (suc n)
    (hi n (NP.≤-trans (NP.m≤m+n i j) le))
    (hj n (NP.≤-trans (NP.m≤n+m j i) le))

MathieuOrbitNormal : (Nat → Nat) → Set
MathieuOrbitNormal p = ∀ m w → w < 10 ^ m → ∀ q →
  Σ Nat (λ cutoff → ∀ n → cutoff ≤ n →
    suc q * O.orbitError p m w (suc n) (M.sizePred m w) (M.mass p m w (suc n)) ≤ suc n)

forward : ∀ p → MathieuOrbitNormal p → N.DecimalNormal p
forward p = O.orbitNormalForward p M.sizePred (M.mass p)

backward : ∀ p → N.DecimalNormal p → MathieuOrbitNormal p
backward p normal m w valid q
  with finiteCutoff p m (suc q * (3 * suc (M.sizePred m w))) (M.orbitWords m w valid) normal
... | cutoff , pay = cutoff , λ n le →
  let
    k = suc (M.sizePred m w)
    t = suc q * (3 * k)
    e = maxGap (λ v → N.discrepancy p m v (suc n)) (M.orbitWords m w valid)
    h = reverseBound (10 ^ m) (suc n) (λ v → N.count p m v (suc n))
      (w , valid) (M.orbitTail m w) e NP.≤-refl
    scaled : suc q * O.orbitError p m w (suc n) (M.sizePred m w) (M.mass p m w (suc n)) ≤
      suc q * ((3 * k) * e)
    scaled = NP.*-mono-≤ NP.≤-refl h
    assoc : suc q * ((3 * k) * e) ≡ t * e
    assoc = solve 3 (λ q k e → q :* (con 3 :* k :* e) := (q :* (con 3 :* k)) :* e)
      refl (suc q) k e
  in NP.≤-trans (subst (λ z → suc q *
      O.orbitError p m w (suc n) (M.sizePred m w) (M.mass p m w (suc n)) ≤ z) assoc scaled)
    (NP.≤-trans (NP.*-mono-≤ (NP.≤-step NP.≤-refl) NP.≤-refl) (pay n le))
