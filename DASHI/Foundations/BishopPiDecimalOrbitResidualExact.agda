module DASHI.Foundations.BishopPiDecimalOrbitResidualExact where

-- Signed orbit disintegration on the literal finite empirical counts.
-- The orbit total C, orbit size k and B=10^m are retained, not projected.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Data.Nat.Base using (_^_; _≤_; _<_; z≤n; s≤s)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import Data.Product using (_×_; _,_; Σ; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (subst; sym)
import Data.Nat.Properties as NP
import DASHI.Core.FiniteProjectedKernelDiscrepancyExact as Gap
import DASHI.Foundations.BishopPiDecimalDeBruijnResetExact as Reset
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as Normal

-- k(Bc-N)=B(kc-C)+(BC-kN), group completion without Nat subtraction.
orbitBalance : ∀ B k c C N →
  k * (B * c) + (B * C + k * N) ≡
  k * N + (B * (k * c) + B * C)
orbitBalance B k c C N =
  solve 5 (λ B k c C N → k :* (B :* c) :+ (B :* C :+ k :* N)
    := k :* N :+ (B :* (k :* c) :+ B :* C)) refl B k c C N

-- More useful cancellation of the middle orbit mass:
-- k*Bc + B*C + k*N is the rearranged equality of the two signed
-- residual pairs; use the original sample count (not independent mass).
actualOrbitBalance : ∀ p m w n k C →
  k * ((10 ^ m) * Normal.count p m w n) + ((10 ^ m) * C + k * n)
  ≡ k * n + ((10 ^ m) * (k * Normal.count p m w n) + (10 ^ m) * C)
actualOrbitBalance p m w n k C =
  orbitBalance (10 ^ m) k (Normal.count p m w n) C n


-- Both directed bounds of the original natAbsDiff, constructed by
-- simultaneous recursion. Reuse Reset.absDiffBound for the converse.
gapDirected : ∀ a b →
  (a ≤ b + Gap.natAbsDiff a b) × (b ≤ a + Gap.natAbsDiff a b)
gapDirected zero b = z≤n , NP.≤-refl
gapDirected (suc a) zero = NP.≤-refl , z≤n
gapDirected (suc a) (suc b) with gapDirected a b
... | l , r = s≤s l , s≤s r

scaleLe : ∀ B a b e → a ≤ b + e → B * a ≤ B * b + B * e
scaleLe B a b e h =
  subst (B * a ≤_)
    (solve 3 (λ B b e → B :* (b :+ e) := B :* b :+ B :* e) refl B b e)
    (NP.*-mono-≤ NP.≤-refl h)

addLe : ∀ a b c d e f → a ≤ b + e → c ≤ d + f →
  a + c ≤ (b + d) + (e + f)
addLe a b c d e f h j =
  subst (a + c ≤_)
    (solve 4 (λ b d e f → (b :+ e) :+ (d :+ f) := (b :+ d) :+ (e :+ f))
      refl b d e f)
    (NP.+-mono-≤ h j)

unscaleLe : ∀ k a b e → suc k * a ≤ suc k * b + e → a ≤ b + e
unscaleLe k a b e h =
  NP.*-cancelˡ-≤ (suc k)
    (NP.≤-trans h
      (subst ((suc k * b + e) ≤_)
        (sym (solve 3 (λ k b e → k :* (b :+ e) := k :* b :+ k :* e)
          refl (suc k) b e))
        (NP.+-mono-≤ NP.≤-refl (NP.m≤n*m e (suc k)))))

withinGap : Nat → Nat → Nat → Nat
withinGap k c C = Gap.natAbsDiff (k * c) C

betweenGap : Nat → Nat → Nat → Nat → Nat
betweenGap B k C N = Gap.natAbsDiff (B * C) (k * N)

-- Finite quantitative orbit weld. Positive k is explicit. No division,
-- count smoothing or loss of zero is used. It works for every actual
-- orbit size and every finite count vector.
orbitPointwiseBound : ∀ B k c C N →
  Gap.natAbsDiff (B * c) N ≤
    B * withinGap (suc k) c C + betweenGap B (suc k) C N
orbitPointwiseBound B k c C N =
  let
    K = suc k
    x = B * (K * c) + B * C
    y = B * C + K * N
    e = withinGap K c C
    f = betweenGap B K C N
    eq : x + K * N ≡ K * (B * c) + y
    eq = solve 5 (λ B K c C N →
      (B :* (K :* c) :+ B :* C) :+ K :* N
      := K :* (B :* c) :+ (B :* C :+ K :* N)) refl B K c C N
    xy : x ≤ y + (B * e + f)
    xy = addLe (B * (K * c)) (B * C) (B * C) (K * N) (B * e) f
      (scaleLe B (K * c) C e (proj₁ (gapDirected (K * c) C)))
      (proj₁ (gapDirected (B * C) (K * N)))
    yx : y ≤ x + (B * e + f)
    yx = addLe (B * C) (B * (K * c)) (K * N) (B * C) (B * e) f
      (scaleLe B C (K * c) e (proj₂ (gapDirected (K * c) C)))
      (proj₂ (gapDirected (B * C) (K * N)))
  in Reset.absDiffBound (B * c) N (B * e + f)
    (unscaleLe k (B * c) N _ (Reset.balanceDirected _ _ _ _ _ eq xy))
    (unscaleLe k N (B * c) _ (Reset.balanceReverse _ _ _ _ _ eq yx))

-- An orbit enumeration supplies k+1 and its actual mass C at each w.
-- No claim of uniformity is built into the enumeration. The analytic
-- bound is an explicit argument to the original normality endpoint.
orbitError : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat
orbitError p m w n k C =
  (10 ^ m) * withinGap (suc k) (Normal.count p m w n) C
  + betweenGap (10 ^ m) (suc k) C n

orbitErrorBoundsDiscrepancy : ∀ p m w n k C →
  Normal.discrepancy p m w n ≤ orbitError p m w n k C
orbitErrorBoundsDiscrepancy p m w n k C =
  orbitPointwiseBound (10 ^ m) k (Normal.count p m w n) C n

orbitNormalForward : ∀ p
  (sizePred : Nat → Nat → Nat)
  (mass : Nat → Nat → Nat → Nat) →
  (∀ m w → w < 10 ^ m → ∀ q → Σ Nat (λ cutoff → ∀ n → cutoff ≤ n →
    suc q * orbitError p m w (suc n) (sizePred m w) (mass m w (suc n)) ≤ suc n)) →
  Normal.DecimalNormal p
orbitNormalForward p sizePred mass estimate m w bound q
  with estimate m w bound q
... | cutoff , pay = cutoff , λ n le →
  NP.≤-trans
    (NP.*-mono-≤ NP.≤-refl
      (orbitErrorBoundsDiscrepancy p m w (suc n) (sizePred m w) (mass m w (suc n))))
    (pay n le)
