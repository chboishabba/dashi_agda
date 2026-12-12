module DASHI.Foundations.BishopPiDecimalOneSidedWindowExact where

-- Noncyclic padded window mass on original decimal word observations.
-- Classical finite summation/positive-part bound. DASHI source weld;
-- JMD architecture separately attributed. Source-written, kernel pending.
-- Quadratic/covariance proof is separately in the proof document.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_; _<_; _^_; _∸_; s≤s)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
open import Relation.Nullary using (yes; no)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as N
import DASHI.Foundations.BishopPiDecimalRankedMatchingExact as Match

-- Natural-index chart: pad the observation signal, never digit zero.
truncate : Nat → (Nat → Nat) → Nat → Nat
truncate zero f i = zero
truncate (suc n) f zero = f zero
truncate (suc n) f (suc i) = truncate n (λ j → f (suc j)) i

truncatedSum : ∀ n f → N.sum n (truncate n f) ≡ N.sum n f
truncatedSum zero f = refl
truncatedSum (suc n) f =
  cong (f zero +_) (truncatedSum n (λ j → f (suc j)))

Supported : (Nat → Nat) → Nat → Set
Supported f n = ∀ i → n ≤ i → f i ≡ zero

truncatedSupport : ∀ n f → Supported (truncate n f) n
truncatedSupport zero f i le = refl
truncatedSupport (suc n) f zero ()
truncatedSupport (suc n) f (suc i) (s≤s le) =
  truncatedSupport n (λ j → f (suc j)) i le

sumExtend : ∀ f n t → Supported f n → N.sum (n + t) f ≡ N.sum n f
sumExtend f n zero support rewrite NP.+-identityʳ n = refl
sumExtend f n (suc t) support rewrite NP.+-suc n t
  | N.sumEnd (n + t) f | support (n + t) (NP.m≤m+n n t)
  | NP.+-identityʳ (N.sum (n + t) f) = sumExtend f n t support

shift : (Nat → Nat) → Nat → Nat
shift f zero = zero
shift f (suc i) = f i

smooth : (Nat → Nat) → Nat → Nat → Nat
smooth f zero i = zero
smooth f (suc h) i = f i + shift (smooth f h) i

-- N+H windows include a final harmless zero window. This indexing
-- avoids negative Nat starts; the diagnostic uses N+H-1 nonempty
-- windows. Both have the same total and deficit mass for N,H>0.
smoothTotal : ∀ f n h → Supported f n →
  N.sum (n + h) (smooth f h) ≡ h * N.sum n f
smoothTotal f n zero support = N.sumZero (n + zero)
smoothTotal f n (suc h) support =
  trans (cong (λ k → N.sum k (smooth f (suc h))) (NP.+-suc n h))
    (trans (N.sumPlus (suc (n + h)) f (shift (smooth f h)))
      (cong₂ _+_
        (trans (cong (λ k → N.sum k f) (sym (NP.+-suc n h)))
          (sumExtend f n (suc h) support))
        (smoothTotal f n h support)))

sumScale : ∀ n b f → N.sum n (λ i → b * f i) ≡ b * N.sum n f
sumScale zero b f = sym (NP.*-zeroʳ b)
sumScale (suc n) b f rewrite sumScale n b (λ i → f (suc i)) =
  solve 3 (λ b x y → b :* x :+ b :* y := b :* (x :+ y))
    refl b (f zero) (N.sum n (λ i → f (suc i)))

sumMono : ∀ n (f g : Nat → Nat) → (∀ i → f i ≤ g i) →
  N.sum n f ≤ N.sum n g
sumMono zero f g le = NP.≤-refl
sumMono (suc n) f g le = NP.+-mono-≤ (le zero)
  (sumMono n (λ i → f (suc i)) (λ i → g (suc i)) (λ i → le (suc i)))

massSignal : Nat → Nat → Nat
massSignal n = truncate n (λ _ → 1)

hitSignal : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat
hitSignal p m w n = truncate n (λ i → (10 ^ m) * N.indicator (N.window p m i) w)

massTotal : ∀ n h → N.sum (n + h) (smooth (massSignal n) h) ≡ h * n
massTotal n h =
  trans (smoothTotal (massSignal n) n h (truncatedSupport n (λ _ → 1)))
    (cong (h *_) (trans (truncatedSum n (λ _ → 1))
      (trans (Match.sumConst n 1) (NP.*-identityʳ n))))

hitTotal : ∀ p m w n h → N.sum (n + h) (smooth (hitSignal p m w n) h) ≡
  h * ((10 ^ m) * N.count p m w n)
hitTotal p m w n h =
  let f = λ i → (10 ^ m) * N.indicator (N.window p m i) w
  in trans (smoothTotal (hitSignal p m w n) n h (truncatedSupport n f))
    (cong (h *_) (trans (truncatedSum n f)
      (sumScale n (10 ^ m) (λ i → N.indicator (N.window p m i) w))))

-- Opposite sign is not erased from source; positive part is a
-- particular declared consumer of the two retained channels.
deficit : (Nat → Nat) → Nat → Nat → Nat → Nat → Nat
deficit p m w n h =
  N.sum (n + h) (λ i →
    smooth (massSignal n) h i ∸ smooth (hitSignal p m w n) h i)

positiveBound : ∀ a b → a ≤ b + (a ∸ b)
positiveBound a b with b NP.≤? a
... | yes le = subst (a ≤_) (sym (NP.m+[n∸m]≡n le)) NP.≤-refl
... | no le = NP.≤-trans (NP.<⇒≤ (NP.≰⇒> le)) (NP.m≤m+n b (a ∸ b))

wordBound : ∀ p m w n h →
  h * n ≤ h * ((10 ^ m) * N.count p m w n) + deficit p m w n h
wordBound p m w n h =
  let a = smooth (massSignal n) h
      b = smooth (hitSignal p m w n) h
      e = λ i → a i ∸ b i
      point = sumMono (n + h) a (λ i → b i + e i) (λ i → positiveBound (a i) (b i))
      sumEq = trans (N.sumPlus (n + h) b e)
        (cong (λ v → v + N.sum (n + h) e) (hitTotal p m w n h))
  in subst (λ v → h * n ≤ v) sumEq
    (subst (λ v → v ≤ N.sum (n + h) (λ i → b i + e i)) (massTotal n h) point)

-- At the literal least-frequency word, the common uniform mass
-- cancels and leaves H*U bounded by the one-sided local deficits.
bottleneckBound : ∀ p m n h (r : Match.PackMass p m n) →
  Σ Nat (λ w → (w < 10 ^ m) ×
    (h * Match.PackMass.unmatched r ≤ deficit p m w n h))
bottleneckBound p m n h r with Match.PackMass.bottleneck r
... | w , valid , eq =
  let B = 10 ^ m
      k = Match.PackMass.packs r
      U = Match.PackMass.unmatched r
      E = deficit p m w n h
      A = h * (B * k)
      leftEq : h * n ≡ h * U + A
      leftEq = trans (cong (h *_) (Match.PackMass.totalEq r))
        (solve 3 (λ h a u → h :* (a :+ u) := h :* u :+ h :* a)
          refl h (B * k) U)
      rightEq : h * (B * N.count p m w n) ≡ A
      rightEq = cong (λ x → h * (B * x)) eq
      pay : h * U + A ≤ A + E
      pay = subst (λ x → x ≤ A + E) leftEq
        (subst (λ x → h * n ≤ x + E) rightEq (wordBound p m w n h))
  in w , valid , NP.+-cancelʳ-≤ A (h * U) E
    (subst (h * U + A ≤_) (NP.+-comm A E) pay)
