module DASHI.Biology.SpikeSynchronousPartitionExact where

open import DASHI.Core.Prelude
import DASHI.Biology.ConnectomeTrajectoryTransportExact as T

-- Incoming-equitable source specialization. No extensional equality of
-- functions and no assumption that anatomical annotation is a symmetry.
-- Local includes voltage, synaptic channels, refractory and entire delay
-- history at the fixed global phase. Both incoming nonnegative channels
-- must be paid separately. Drive is the registered sensory-port value.
module Synchronous
  (Fine Block Local Channel Drive Input Event : Set)
  (colour : Fine → Block)
  (localStep : Local → Channel → Channel → Drive → Local)
  (finePositive fineNegative : (Fine → Local) → Fine → Channel)
  (blockPositive blockNegative : (Block → Local) → Block → Channel)
  (fineDrive : Input → Fine → Drive)
  (blockDrive : Input → Block → Drive)
  (emit : Local → Event)
  (positiveSquare : ∀ (x : Fine → Local) (y : Block → Local) →
    (∀ i → x i ≡ y (colour i)) →
    ∀ i → finePositive x i ≡ blockPositive y (colour i))
  (negativeSquare : ∀ (x : Fine → Local) (y : Block → Local) →
    (∀ i → x i ≡ y (colour i)) →
    ∀ i → fineNegative x i ≡ blockNegative y (colour i))
  (driveSquare : ∀ u i → fineDrive u i ≡ blockDrive u (colour i)) where

  Related : (Fine → Local) → (Block → Local) → Set
  Related x y = ∀ i → x i ≡ y (colour i)

  fineStep : (Fine → Local) → Input → Fine → Local
  fineStep x u i = localStep (x i) (finePositive x i) (fineNegative x i) (fineDrive u i)

  blockStep : (Block → Local) → Input → Block → Local
  blockStep y u j = localStep (y j) (blockPositive y j) (blockNegative y j) (blockDrive u j)

  stepRelated : ∀ {x y} → Related x y → (u : Input) →
    Related (fineStep x u) (blockStep y u)
  stepRelated {x} {y} r u i
    rewrite r i | positiveSquare x y r i | negativeSquare x y r i | driveSquare u i = refl

  lift : (Block → Local) → Fine → Local
  lift y i = y (colour i)

  liftedRelated : (y : Block → Local) → Related (lift y) y
  liftedRelated y i = refl

  trajectoryRelated : ∀ {x y} → Related x y → (word : T.Drives Input) →
    Related (T.run fineStep x word) (T.run blockStep y word)
  trajectoryRelated r T.done = r
  trajectoryRelated r (T.more u rest) = trajectoryRelated (stepRelated r u) rest

  sourceEvent : ∀ {x y} → Related x y → (word : T.Drives Input) →
    ∀ i → emit (T.run fineStep x word i) ≡
          emit (T.run blockStep y word (colour i))
  sourceEvent r word i = cong emit (trajectoryRelated r word i)

  -- Bidi on the admitted synchronous image, with an actual representative.
  module Representatives (rep : Block → Fine)
    (rightColour : ∀ j → colour (rep j) ≡ j) where

    restrict : (Fine → Local) → Block → Local
    restrict x j = x (rep j)

    restrictLift : ∀ y j → restrict (lift y) j ≡ y j
    restrictLift y j = cong y (rightColour j)

    liftRestrict : ∀ {x y} → Related x y → ∀ i →
      lift (restrict x) i ≡ x i
    liftRestrict {x} {y} r i =
      trans (r (rep (colour i)))
        (trans (cong y (rightColour (colour i))) (sym (r i)))

-- Source compiler must inhabit the two channel squares with exact
-- incoming row sums, and the sensory square with actual port weights.
-- Floating thresholds, native arithmetic, physical readout multiplicity,
-- source graph identity and arbitrary nonsynchronous states are separate.
