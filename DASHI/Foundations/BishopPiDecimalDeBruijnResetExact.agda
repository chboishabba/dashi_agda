module DASHI.Foundations.BishopPiDecimalDeBruijnResetExact where

-- Source-written; kernel pending. Finite reset, not actual pi mixing.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_^_; _∸_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym; subst)
import DASHI.Core.FiniteProjectedKernelDiscrepancyExact as Gap
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as Normal
import DASHI.Foundations.BishopPiDecimalValuationDeBruijnExact as Geometry

Digit : Set
Digit = Geometry.Digit

Word : Nat → Set
Word m = Vec Digit m

Mass : Nat → Set
Mass m = Word m → Nat

sumFin : ∀ n → (Fin n → Nat) → Nat
sumFin zero f = zero
sumFin (suc n) f = f F.zero + sumFin n (λ i → f (F.suc i))

sumFinCong : ∀ n (f g : Fin n → Nat) →
  (∀ i → f i ≡ g i) → sumFin n f ≡ sumFin n g
sumFinCong zero f g eq = refl
sumFinCong (suc n) f g eq
  rewrite eq F.zero | sumFinCong n (λ i → f (F.suc i))
    (λ i → g (F.suc i)) (λ i → eq (F.suc i)) = refl

-- Drop the LAST digit (real-prefix direction).
dropLast : ∀ {m} → Word (suc m) → Word m
dropLast {zero} (d ∷ []) = []
dropLast {suc m} (d ∷ rest) = d ∷ dropLast rest

-- Sum over PREPENDED digits (incoming edge direction).
prependSum : ∀ {m} → Mass (suc m) → Mass m
prependSum c w = sumFin 10 (λ d → c (d ∷ w))

lift : ∀ {m} → Mass m → Mass (suc m)
lift c w = c (dropLast w)

-- The transpose of the ten-regular de Bruijn adjacency.
-- At depth zero the single vertex has ten labelled loops.
step : ∀ {m} → Mass m → Mass m
step {zero} c [] = sumFin 10 (λ _ → c [])
step {suc m} c w = lift (prependSum c) w

stepCong : ∀ {m} (c d : Mass m) →
  (∀ w → c w ≡ d w) → ∀ w → step c w ≡ step d w
stepCong {zero} c d eq [] =
  sumFinCong 10 _ _ (λ _ → eq [])
stepCong {suc m} c d eq w =
  sumFinCong 10 _ _ (λ a → eq (a ∷ dropLast w))

stepLift : ∀ {m} (c : Mass m) (w : Word (suc m)) →
  step (lift c) w ≡ lift (step c) w
stepLift {zero} c (a ∷ []) = refl
stepLift {suc m} c w = refl

iterate : ∀ {m} → Nat → Mass m → Mass m
iterate zero c = c
iterate (suc n) c = iterate n (step c)

iterateCong : ∀ {m} n (c d : Mass m) →
  (∀ w → c w ≡ d w) → ∀ w → iterate n c w ≡ iterate n d w
iterateCong zero c d eq w = eq w
iterateCong (suc n) c d eq w =
  iterateCong n (step c) (step d) (stepCong c d eq) w

iterateLift : ∀ {m} n (c : Mass m) (w : Word (suc m)) →
  iterate n (lift c) w ≡ lift (iterate n c) w
iterateLift zero c w = refl
iterateLift (suc n) c w =
  trans (iterateCong n (step (lift c)) (lift (step c)) (stepLift c) w)
    (iterateLift n (step c) w)

-- Literal finite sum over all 10^m words by nested digit enumeration.
total : ∀ m → Mass m → Nat
total zero c = c []
total (suc m) c = total m (prependSum c)

-- Exact reset after m steps for EVERY input count function.
-- No Perron theorem, spectral hypothesis, or random transition assumption.
reset : ∀ m (c : Mass m) (w : Word m) →
  iterate m c w ≡ total m c
reset zero c [] = refl
reset (suc m) c w =
  trans (iterateLift m (prependSum c) w)
    (reset m (prependSum c) (dropLast w))

-- Scaled telescoping orbit: A_j = 10^(m-j) (M^j c)(w).
scaled : ∀ m → Mass m → Word m → Nat → Nat
scaled m c w j = (10 ^ (m ∸ j)) * iterate j c w

scaledEnd : ∀ m (c : Mass m) w →
  scaled m c w m ≡ total m c
scaledEnd m c w rewrite NP.n∸n≡0 m | reset m c w =
  NP.*-identityˡ (total m c)

-- Signed finite telescope without subtracting natural-number counts.
-- sum_j (A_j-A_(j+1)) = 10^m c(w)-N.
-- To express the inverse in powers of the one-step defect, additionally
-- use linearity of step; no such bound for the pi empirical c is assumed.
scaledTelescope : ∀ m (c : Mass m) (w : Word m) →
  Normal.sum m (scaled m c w) + total m c ≡
  (10 ^ m) * c w + Normal.sum m (λ j → scaled m c w (suc j))
scaledTelescope m c w =
  trans (cong (λ a → Normal.sum m (scaled m c w) + a)
    (sym (scaledEnd m c w)))
    (Normal.flowBalance m (scaled m c w))


-- Exact positive/negative group-completion inverse, without assuming
-- subtraction on Nat or pointwise nonnegativity of the signed defect.
scaleMass : ∀ {m} → Nat → Mass m → Mass m
scaleMass k c w = k * c w

sumFinScale : ∀ n k (f : Fin n → Nat) →
  sumFin n (λ i → k * f i) ≡ k * sumFin n f
sumFinScale zero k f = sym (NP.*-zeroʳ k)
sumFinScale (suc n) k f
  rewrite sumFinScale n k (λ i → f (F.suc i)) =
  solve 3 (λ k a b → k :* a :+ k :* b := k :* (a :+ b))
    refl k (f F.zero) (sumFin n (λ i → f (F.suc i)))

stepScale : ∀ {m} k (c : Mass m) w →
  step (scaleMass k c) w ≡ scaleMass k (step c) w
stepScale {zero} k c [] = sumFinScale 10 k (λ _ → c [])
stepScale {suc m} k c w = sumFinScale 10 k (λ d → c (d ∷ dropLast w))

-- inverseSum n f = sum_{j<n} 10^(n-1-j) M^j f, using
-- the original step (not a second adjacency matrix).
inverseSum : ∀ {m} → Nat → Mass m → Mass m
inverseSum zero c w = zero
inverseSum (suc n) c w = (10 ^ n) * c w + inverseSum n (step c) w

inverseCong : ∀ {m} n (c d : Mass m) →
  (∀ w → c w ≡ d w) → ∀ w → inverseSum n c w ≡ inverseSum n d w
inverseCong zero c d eq w = refl
inverseCong (suc n) c d eq w
  rewrite eq w | inverseCong n (step c) (step d) (stepCong c d eq) w = refl

inverseBalance : ∀ {m} n (c : Mass m) w →
  inverseSum n (scaleMass 10 c) w + iterate n c w ≡
  (10 ^ n) * c w + inverseSum n (step c) w
inverseBalance zero c w =
  sym (trans (cong (_+ zero) (NP.*-identityˡ (c w))) (NP.+-identityʳ (c w)))
inverseBalance (suc n) c w =
  trans
    (cong (λ x → ((10 ^ n) * (10 * c w) + x) + iterate n (step c) w)
      (inverseCong n (step (scaleMass 10 c)) (scaleMass 10 (step c))
        (stepScale 10 c) w))
    (trans (NP.+-assoc ((10 ^ n) * (10 * c w))
      (inverseSum n (scaleMass 10 (step c)) w) (iterate n (step c) w))
      (trans (cong (((10 ^ n) * (10 * c w)) +_)
        (inverseBalance n (step c) w))
        (solve 4 (λ b x y z →
          b :* (con 10 :* x) :+ (b :* y :+ z)
          := (con 10 :* b) :* x :+ (b :* y :+ z))
          refl (10 ^ n) (c w) (step c w) (inverseSum n (step (step c)) w))))

-- Signed inverse of 10c-Mc: difference of the two inverse sums is
-- exactly 10^m c-total(c). Valid even when the observed total defect
-- vanishes and fine residuals do not.
inverseAtDepth : ∀ m (c : Mass m) w →
  inverseSum m (scaleMass 10 c) w + total m c ≡
  (10 ^ m) * c w + inverseSum m (step c) w
inverseAtDepth m c w =
  trans (cong (inverseSum m (scaleMass 10 c) w +_) (sym (reset m c w)))
    (inverseBalance m c w)


-- Directed error transport; a two-sided pair retains sign. No
-- triangle inequality for a truncated Nat subtraction is assumed.
sumFinError : ∀ n e (f g : Fin n → Nat) →
  (∀ i → f i ≤ g i + e) →
  sumFin n f ≤ sumFin n g + n * e
sumFinError zero e f g h = z≤n
sumFinError (suc n) e f g h =
  subst (sumFin (suc n) f ≤_)
    (solve 4 (λ a b e n →
      (a :+ e) :+ (b :+ n :* e) := (a :+ b) :+ ((con 1 :+ n) :* e))
      refl (g F.zero) (sumFin n (λ i → g (F.suc i))) e n)
    (NP.+-mono-≤ (h F.zero)
      (sumFinError n e (λ i → f (F.suc i)) (λ i → g (F.suc i))
        (λ i → h (F.suc i))))

stepError : ∀ {m} e (c d : Mass m) →
  (∀ w → c w ≤ d w + e) →
  ∀ w → step c w ≤ step d w + 10 * e
stepError {zero} e c d h [] = sumFinError 10 e _ _ (λ _ → h [])
stepError {suc m} e c d h w =
  sumFinError 10 e _ _ (λ i → h (i ∷ dropLast w))

-- Recurrence for the sup norm inverse bound. For n>0 this is
-- n*10^(n-1)*e. The recurrence avoids subtraction in the proof.
errorBudget : Nat → Nat → Nat
errorBudget zero e = zero
errorBudget (suc n) e = (10 ^ n) * e + errorBudget n (10 * e)

inverseError : ∀ {m} n e (c d : Mass m) →
  (∀ w → c w ≤ d w + e) →
  ∀ w → inverseSum n c w ≤ inverseSum n d w + errorBudget n e
inverseError zero e c d h w = z≤n
inverseError (suc n) e c d h w =
  subst (inverseSum (suc n) c w ≤_)
    (solve 5 (λ b x e y z →
      b :* (x :+ e) :+ (y :+ z)
      := (b :* x :+ y) :+ (b :* e :+ z))
      refl (10 ^ n) (d w) e (inverseSum n (step d) w) (errorBudget n (10 * e)))
    (NP.+-mono-≤ (NP.*-mono-≤ NP.≤-refl (h w))
      (inverseError n (10 * e) (step c) (step d) (stepError e c d h) w))

-- If x+b=a+y and x <= y+e, cancel y to bound a by b+e.
balanceDirected : ∀ a b x y e → x + b ≡ a + y →
  x ≤ y + e → a ≤ b + e
balanceDirected a b x y e eq h =
  NP.+-cancelʳ-≤ y a (b + e)
    (subst (λ z → z ≤ (b + e) + y) eq
      (subst (x + b ≤_)
        (solve 3 (λ y e b → (y :+ e) :+ b := (b :+ e) :+ y)
          refl y e b)
        (NP.+-mono-≤ h NP.≤-refl)))

balanceReverse : ∀ a b x y e → x + b ≡ a + y →
  y ≤ x + e → b ≤ a + e
balanceReverse a b x y e eq h =
  balanceDirected b a y x e
    (trans (NP.+-comm y a) (trans (sym eq) (NP.+-comm x b))) h

absDiffBound : ∀ a b e → a ≤ b + e → b ≤ a + e →
  Gap.natAbsDiff a b ≤ e
absDiffBound zero b e ab ba = ba
absDiffBound (suc a) zero e ab ba = ab
absDiffBound (suc a) (suc b) e (s≤s ab) (s≤s ba) =
  absDiffBound a b e ab ba

-- Native fixed-depth inverse error bound. Uniform (pointwise) error
-- suffices because the word set at each fixed depth is finite.
inversePointwiseBound : ∀ m e (c : Mass m) →
  (∀ w → 10 * c w ≤ step c w + e) →
  (∀ w → step c w ≤ 10 * c w + e) →
  ∀ w → Gap.natAbsDiff ((10 ^ m) * c w) (total m c) ≤ errorBudget m e
inversePointwiseBound m e c ab ba w =
  absDiffBound ((10 ^ m) * c w) (total m c) (errorBudget m e)
    (balanceDirected _ _ _ _ _ (inverseAtDepth m c w)
      (inverseError m e (scaleMass 10 c) (step c) ab w))
    (balanceReverse _ _ _ _ _ (inverseAtDepth m c w)
      (inverseError m e (step c) (scaleMass 10 c) ba w))

-- Explicit homogeneous constant, paying the epsilon rescaling without
-- introducing any dependence on N or the source trajectory.
budgetHomogeneous : ∀ n e → errorBudget n e ≡ errorBudget n 1 * e
budgetHomogeneous zero e = refl
budgetHomogeneous (suc n) e
  rewrite budgetHomogeneous n (10 * e) | budgetHomogeneous n (10 * 1) =
  solve 3 (λ b c e →
    b :* e :+ c :* (con 10 :* e)
    := (b :* con 1 :+ c :* (con 10 :* con 1)) :* e)
    refl (10 ^ n) (errorBudget n 1) e
