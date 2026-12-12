module DASHI.ComputerScience.HyperfabricEndpointBucketExact where

-- Reverse from Paper 9's actual one-floor/strict-upper consumer.
-- Positive rational corners only, matching the native pi producer.
-- Reuses the ordered projective scale algebra. No new graph or real owner.
open import DASHI.Core.Prelude
import DASHI.ComputerScience.HyperfabricOrderedProjectiveProductExact as P

leUp : ∀ k {a b : Nat} → a ≤ b → suc k * a ≤ suc k * b
leUp k h = *-mono-≤ ≤-refl h

leDown : ∀ k {a b : Nat} → suc k * a ≤ suc k * b → a ≤ b
leDown k h = *-cancelˡ-≤ (suc k) h

ltUp : ∀ k {a b : Nat} → a < b → suc k * a < suc k * b
ltUp k {a} {b} h rewrite *-comm (suc k) a | *-comm (suc k) b =
  *-monoˡ-< (suc k) h

ltDown : ∀ k {a b : Nat} → suc k * a < suc k * b → a < b
ltDown k {a} {b} = *-cancelˡ-< (suc k) a b

record Corner : Set where
  constructor corner
  field numerator denominator : Nat
open Corner public

scale : Nat → Corner → Corner
scale k (corner n d) = corner (k * n) (k * d)

record Lower (x : Nat) (c : Corner) : Set where
  field
    positiveDen : 1 ≤ denominator c
    lowerBound : x * denominator c ≤ numerator c
    remainderBound : numerator c < suc x * denominator c
open Lower public

record Upper (x : Nat) (c : Corner) : Set where
  field
    positiveDenU : 1 ≤ denominator c
    strictUpper : numerator c < suc x * denominator c
open Upper public

Ordered : Corner → Corner → Set
Ordered l u = numerator l * denominator u ≤ numerator u * denominator l

-- Retaining the lower quotient and its remainder inequality is sufficient;
-- the upper quotient need not be generated. The endpoint order is separate.
record Bucket (x : Nat) (l u : Corner) : Set where
  field lower : Lower x l
        upper : Upper x u
        ordered : Ordered l u
open Bucket public

positiveUp : ∀ k d → 1 ≤ d → 1 ≤ suc k * d
positiveUp k d h = *-mono-≤ (s≤s z≤n) h

positiveDown : ∀ k d → 1 ≤ suc k * d → 1 ≤ d
positiveDown k zero h rewrite *-zeroʳ (suc k) = h
positiveDown k (suc d) h = s≤s z≤n

lowerUp : ∀ k x c → Lower x c → Lower x (scale (suc k) c)
lowerUp k x (corner n d) h = record
  { positiveDen = positiveUp k d (positiveDen h)
  ; lowerBound = subst (λ v → v ≤ suc k * n)
      (sym (P.rightScale (suc k) x d)) (leUp k (lowerBound h))
  ; remainderBound = subst (λ v → suc k * n < v)
      (sym (P.rightScale (suc k) (suc x) d)) (ltUp k (remainderBound h))
  }

lowerDown : ∀ k x c → Lower x (scale (suc k) c) → Lower x c
lowerDown k x (corner n d) h = record
  { positiveDen = positiveDown k d (positiveDen h)
  ; lowerBound = leDown k (subst (λ v → v ≤ suc k * n)
      (P.rightScale (suc k) x d) (lowerBound h))
  ; remainderBound = ltDown k (subst (λ v → suc k * n < v)
      (P.rightScale (suc k) (suc x) d) (remainderBound h))
  }

upperUp : ∀ k x c → Upper x c → Upper x (scale (suc k) c)
upperUp k x (corner n d) h = record
  { positiveDenU = positiveUp k d (positiveDenU h)
  ; strictUpper = subst (λ v → suc k * n < v)
      (sym (P.rightScale (suc k) (suc x) d)) (ltUp k (strictUpper h))
  }

upperDown : ∀ k x c → Upper x (scale (suc k) c) → Upper x c
upperDown k x (corner n d) h = record
  { positiveDenU = positiveDown k d (positiveDenU h)
  ; strictUpper = ltDown k (subst (λ v → suc k * n < v)
      (P.rightScale (suc k) (suc x) d) (strictUpper h))
  }

orderedUp : ∀ k j l u → Ordered l u →
  Ordered (scale (suc k) l) (scale (suc j) u)
orderedUp k j (corner a b) (corner c d) h
  rewrite P.bothScale (suc k) (suc j) a d
        | P.bothScale (suc j) (suc k) c b
        | *-comm (suc j) (suc k) =
  *-mono-≤ ≤-refl h

orderedDown : ∀ k j l u →
  Ordered (scale (suc k) l) (scale (suc j) u) → Ordered l u
orderedDown k j (corner a b) (corner c d) h =
  leDown k (leDown j (subst
    (λ v → suc j * (suc k * (a * d)) ≤ v)
    (P.leftScale (suc j) (suc k) (c * b))
    (subst (λ v → v ≤ (suc j * suc k) * (c * b))
      (sym (P.leftScale (suc j) (suc k) (a * d)))
      (subst (λ v → v ≤ (suc j * suc k) * (c * b))
        (cong (_* (a * d)) (*-comm (suc k) (suc j)))
        (subst (λ v → (suc k * suc j) * (a * d) ≤ v)
          (P.bothScale (suc j) (suc k) c b)
          (subst (λ v → v ≤ (suc j * c) * (suc k * b))
            (P.bothScale (suc k) (suc j) a d) h))))))

-- Independently scaled corners: the positive common factors are irrelevant
-- to admission; equality at the upper boundary remains a refusal.
bucketUp : ∀ k j x l u → Bucket x l u →
  Bucket x (scale (suc k) l) (scale (suc j) u)
bucketUp k j x l u h = record
  { lower = lowerUp k x l (lower h)
  ; upper = upperUp j x u (upper h)
  ; ordered = orderedUp k j l u (ordered h)
  }

bucketDown : ∀ k j x l u →
  Bucket x (scale (suc k) l) (scale (suc j) u) → Bucket x l u
bucketDown k j x l u h = record
  { lower = lowerDown k x l (lower h)
  ; upper = upperDown j x u (upper h)
  ; ordered = orderedDown k j l u (ordered h)
  }

touching : ∀ x d → Upper x (corner (suc x * d) d) → ⊥
touching x d h = <-irrefl refl (strictUpper h)
