module DASHI.Crypto.BoundedRecoveryActionTransportExact where

-- Coordinate change is not a cryptographic reduction. Transport only
-- supplied actions and declared norm/equation certificates, on the
-- existing bounded map. No search or secret producer.
open import DASHI.Core.Prelude
import DASHI.Crypto.BoundedRecoveryResidualWeldExact as W
import DASHI.Crypto.BoundedRecoveryNormChartExact as C

iterate : ∀ {A : Set} → (A → A) → Nat → A → A
iterate f zero x = x
iterate f (suc n) x = f (iterate f n x)

module Transport {M N : W.BoundedMap} (chart : C.Chart M N) where
  lift : (W.Vector M → W.Vector M) → W.Vector N → W.Vector N
  lift f y = C.forth chart (f (C.back chart y))

  commute : ∀ f x → lift f (C.forth chart x) ≡ C.forth chart (f x)
  commute f x = cong (λ z → C.forth chart (f z)) (C.backForth chart x)

  iterateCommute : ∀ f n x →
    iterate (lift f) n (C.forth chart x) ≡ C.forth chart (iterate f n x)
  iterateCommute f zero x = refl
  iterateCommute f (suc n) x =
    trans (cong (lift f) (iterateCommute f n x)) (commute f (iterate f n x))

  iterateTransport : ∀ f n y →
    iterate (lift f) n y ≡ lift (iterate f n) y
  iterateTransport f n y =
    trans (cong (iterate (lift f) n) (sym (C.forthBack chart y)))
      (iterateCommute f n (C.back chart y))

  rootLaw : ∀ f neg n →
    (∀ x → iterate f n x ≡ neg x) →
    ∀ y → iterate (lift f) n y ≡ lift neg y
  rootLaw f neg n law y =
    trans (iterateTransport f n y) (cong (C.forth chart) (law (C.back chart y)))

  normLaw : ∀ f → (∀ x → W.norm M (f x) ≡ W.norm M x) →
    ∀ y → W.norm N (lift f y) ≡ W.norm N y
  normLaw f law y =
    trans (C.normExact chart (f (C.back chart y)))
      (trans (law (C.back chart y)) (C.backNorm chart y))

  -- Transport an independently supplied sublattice membership predicate.
  -- This is closure, not a proof of saturation, rank or semistability.
  member : (W.Vector M → Set) → W.Vector N → Set
  member S y = S (C.back chart y)

  memberForth : ∀ S x → S x → member S (C.forth chart x)
  memberForth S x w = subst S (sym (C.backForth chart x)) w

  memberBack : ∀ S x → member S (C.forth chart x) → S x
  memberBack S x w = subst S (C.backForth chart x) w

  stable : ∀ S f → (∀ x → S x → S (f x)) →
    ∀ y → member S y → member S (lift f y)
  stable S f law y w =
    subst S (sym (C.backForth chart (f (C.back chart y)))) (law (C.back chart y) w)

  stableReverse : ∀ S f →
    (∀ y → member S y → member S (lift f y)) →
    ∀ x → S x → S (f x)
  stableReverse S f law x w =
    memberBack S (f x)
      (subst (member S) (commute f x) (law (C.forth chart x) (memberForth S x w)))
