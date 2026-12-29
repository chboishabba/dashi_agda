{-# OPTIONS --safe #-}
module DASHI.Foundations.Paper9StablePrefixGaugeExact where

-- Classical bicyclic monoid normal form: Q^q P^p with P Q -> identity.
-- Paper 9 cross-GCD per-prime residual association, not arbitrary gcd
-- normalization. Donors: HypergeometricBSplitIntegerMergeExact,
-- Paper9SPVIntegerFibreExact, #1559 deferred projective scale.
-- DASHI application; proof source, kernel acceptance pending.
open import DASHI.Core.Prelude

record Gauge : Set where
  constructor gauge
  field demandCount supplyCount : Nat
open Gauge public

demand supply : Gauge → Gauge
demand (gauge q zero) = gauge (suc q) zero
demand (gauge q (suc p)) = gauge q p
supply (gauge q p) = gauge q (suc p)

demandSupply : (x : Gauge) → demand (supply x) ≡ x
demandSupply (gauge q p) = refl

demands supplies : Nat → Gauge → Gauge
demands zero x = x
demands (suc n) x = demand (demands n x)
supplies zero x = x
supplies (suc n) x = supply (supplies n x)

compose : Gauge → Gauge → Gauge
compose x (gauge q p) = supplies p (demands q x)

composeDemand : (x y : Gauge) → compose x (demand y) ≡ demand (compose x y)
composeDemand x (gauge q zero) = refl
composeDemand x (gauge q (suc p)) = sym (demandSupply (supplies p (demands q x)))

composeSupply : (x y : Gauge) → compose x (supply y) ≡ supply (compose x y)
composeSupply x (gauge q p) = refl

composeDemands : (x y : Gauge) (n : Nat) →
  compose x (demands n y) ≡ demands n (compose x y)
composeDemands x y zero = refl
composeDemands x y (suc n) =
  trans (composeDemand x (demands n y)) (cong demand (composeDemands x y n))

composeSupplies : (x y : Gauge) (n : Nat) →
  compose x (supplies n y) ≡ supplies n (compose x y)
composeSupplies x y zero = refl
composeSupplies x y (suc n) =
  trans (composeSupply x (supplies n y)) (cong supply (composeSupplies x y n))

composeAssoc : (x y z : Gauge) → compose (compose x y) z ≡ compose x (compose y z)
composeAssoc x y (gauge q p) =
  sym (trans (composeSupplies x (demands q y) p)
    (cong (supplies p) (composeDemands x y q)))

-- Recover the actual arithmetic chart from the normal-word action.
demandShift : (n : Nat) (x : Gauge) → demands n (demand x) ≡ demand (demands n x)
demandShift zero x = refl
demandShift (suc n) x = cong demand (demandShift n x)

demandExact : (r q p : Nat) →
  demands r (gauge q p) ≡ gauge (q + (r ∸ p)) (p ∸ r)
demandExact zero q zero rewrite +-identityʳ q = refl
demandExact zero q (suc p) rewrite +-identityʳ q = refl
demandExact (suc r) q zero =
  trans (sym (demandShift r (gauge q zero)))
    (trans (demandExact r (suc q) zero)
      (cong (λ n → gauge n zero) (sym (+-suc q r))))
demandExact (suc r) q (suc p) =
  trans (sym (demandShift r (gauge q (suc p)))) (demandExact r q p)

supplyExact : (s q p : Nat) → supplies s (gauge q p) ≡ gauge q (p + s)
supplyExact zero q p rewrite +-identityʳ p = refl
supplyExact (suc s) q p rewrite supplyExact s q p | +-suc p s = refl

cross : Gauge → Gauge → Gauge
cross (gauge q p) (gauge r s) = gauge (q + (r ∸ p)) ((p ∸ r) + s)

composeExact : (x y : Gauge) → compose x y ≡ cross x y
composeExact (gauge q p) (gauge r s) =
  trans (cong (supplies s) (demandExact r q p))
    (supplyExact s (q + (r ∸ p)) (p ∸ r))

crossAssoc : (x y z : Gauge) → cross (cross x y) z ≡ cross x (cross y z)
crossAssoc x y z =
  trans (sym (composeExact (cross x y) z))
    (trans (cong (λ u → compose u z) (sym (composeExact x y)))
      (trans (composeAssoc x y z)
        (trans (cong (compose x) (composeExact y z))
          (composeExact x (cross y z)))))

-- Scalar cumulative factor is also invariant under the rotation.
matched : Nat → Nat → Nat
matched zero r = zero
matched (suc p) zero = zero
matched (suc p) (suc r) = suc (matched p r)

leftReopens : (p r : Nat) → p ≡ matched p r + (p ∸ r)
leftReopens zero zero = refl
leftReopens zero (suc r) = refl
leftReopens (suc p) zero = refl
leftReopens (suc p) (suc r) = cong suc (leftReopens p r)

rightReopens : (p r : Nat) → r ≡ matched p r + (r ∸ p)
rightReopens zero zero = refl
rightReopens zero (suc r) = refl
rightReopens (suc p) zero = refl
rightReopens (suc p) (suc r) = cong suc (rightReopens p r)

localFactor : Gauge → Gauge → Nat
localFactor x y = matched (supplyCount x) (demandCount y)

supplyConservation : (x y : Gauge) →
  supplyCount x + supplyCount y ≡ localFactor x y + supplyCount (cross x y)
supplyConservation (gauge q p) (gauge r s) =
  trans (cong (_+ s) (leftReopens p r))
    (+-assoc (matched p r) (p ∸ r) s)

leftScale rightScale : Gauge → Gauge → Gauge → Nat
leftScale x y z = localFactor x y + localFactor (cross x y) z
rightScale x y z = localFactor y z + localFactor x (cross y z)

leftConservation : (x y z : Gauge) →
  (supplyCount x + supplyCount y) + supplyCount z ≡
  leftScale x y z + supplyCount (cross (cross x y) z)
leftConservation x y z =
  trans (cong (_+ supplyCount z) (supplyConservation x y))
    (trans (+-assoc (localFactor x y) (supplyCount (cross x y)) (supplyCount z))
      (trans (cong (localFactor x y +_) (supplyConservation (cross x y) z))
        (sym (+-assoc (localFactor x y) (localFactor (cross x y) z)
          (supplyCount (cross (cross x y) z))))))

swapHead : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
swapHead a b c = trans (sym (+-assoc a b c))
  (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

rightConservation : (x y z : Gauge) →
  (supplyCount x + supplyCount y) + supplyCount z ≡
  rightScale x y z + supplyCount (cross x (cross y z))
rightConservation x y z =
  trans (+-assoc (supplyCount x) (supplyCount y) (supplyCount z))
    (trans (cong (supplyCount x +_) (supplyConservation y z))
      (trans (swapHead (supplyCount x) (localFactor y z) (supplyCount (cross y z)))
        (trans (cong (localFactor y z +_) (supplyConservation x (cross y z)))
          (sym (+-assoc (localFactor y z) (localFactor x (cross y z))
            (supplyCount (cross x (cross y z))))))))

cancelSuffix : (a b n : Nat) → a + n ≡ b + n → a ≡ b
cancelSuffix a b zero eq rewrite +-identityʳ a | +-identityʳ b = eq
cancelSuffix a b (suc n) eq rewrite +-suc a n | +-suc b n =
  cancelSuffix a b n (suc-injective eq)

rotationFactor : (x y z : Gauge) → leftScale x y z ≡ rightScale x y z
rotationFactor x y z =
  cancelSuffix (leftScale x y z) (rightScale x y z)
    (supplyCount (cross x (cross y z)))
    (trans (sym (cong (λ g → leftScale x y z + supplyCount g) (crossAssoc x y z)))
      (trans (sym (leftConservation x y z)) (rightConservation x y z)))

-- Remaining formal weld: instantiate the actual finite prime support,
-- lift rotationFactor through prime-power products and the existing
-- signed cross-factor reopening/ordered merge proofs. The finite
-- normal form does not make different postorder trace bytes identical.
