module DASHI.Arithmetic.MonsterCRTFractranReadoutCollisionExact where

-- Classical CRT and Conway FRACTRAN. External fixture: JMD Monster-CRT
-- Codec (https://monster-crt.oneapp.dev/monster-crt-codec.html).
-- Specialization of the existing consumer-indexed collision owner.
-- Source-written; kernel acceptance is separate.

open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (_/_; _%_)
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R

coarse : Nat → Nat
coarse n = n % 9

divisionReadout : Nat → Nat
divisionReadout n = (n / 3) % 9

leftEnabled : 9 % 3 ≡ 0
leftEnabled = refl

rightEnabled : 18 % 3 ≡ 0
rightEnabled = refl

divisionCollision : R.ConsumerRelevantCollision coarse divisionReadout
divisionCollision =
  R.consumer-relevant-collision 9 18 refl (λ ())

fixedResidueNotSufficient :
  R.ConsumerSufficient coarse divisionReadout → ⊥
fixedResidueNotSufficient =
  R.coarseCollisionBlocksSufficiency divisionCollision

-- The observation at the next precision level resolves this collision.
-- This is a concrete witness, not the arbitrary-depth quotient theorem.
liftDistinguishes : 9 % 27 ≡ 18 % 27 → ⊥
liftDistinguishes ()
