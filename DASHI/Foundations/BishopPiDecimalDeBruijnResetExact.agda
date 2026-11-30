module DASHI.Foundations.BishopPiDecimalDeBruijnResetExact where

-- Source-written; kernel pending. Finite reset, not actual pi mixing.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_^_; _∸_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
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
