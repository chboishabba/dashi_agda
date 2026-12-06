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


-- Actual nonnegative dyadic-unit channel aggregation. A row is supplied
-- in source-block order, with the original incidence weights within each
-- group. The compiler must justify that this is a complete partition of
-- the original row. No rational or floating conversion is hidden here.
open import Data.List.Base using (_++_)

sumUnits : List Nat → Nat
sumUnits [] = zero
sumUnits (w ∷ rest) = w + sumUnits rest

selectUnits : Bool → Nat → Nat
selectUnits false w = zero
selectUnits true w = w

markGroup : Bool → List Nat → List Nat
markGroup b [] = []
markGroup b (w ∷ rest) = selectUnits b w ∷ markGroup b rest

groupSum : ∀ b ws → sumUnits (markGroup b ws) ≡ selectUnits b (sumUnits ws)
groupSum false [] = refl
groupSum false (w ∷ rest) = groupSum false rest
groupSum true [] = refl
groupSum true (w ∷ rest) = cong (λ z → w + z) (groupSum true rest)

sumAppend : ∀ xs ys → sumUnits (xs ++ ys) ≡ sumUnits xs + sumUnits ys
sumAppend [] ys = refl
sumAppend (w ∷ rest) ys =
  trans (cong (λ z → w + z) (sumAppend rest ys))
    (sym (+-assoc w (sumUnits rest) (sumUnits ys)))

expandRow : List (Bool × List Nat) → List Nat
expandRow [] = []
expandRow ((b , ws) ∷ rest) = markGroup b ws ++ expandRow rest

aggregateRow : List (Bool × List Nat) → Nat
aggregateRow [] = zero
aggregateRow ((b , ws) ∷ rest) =
  selectUnits b (sumUnits ws) + aggregateRow rest

selectedIncidencesEqualBlockSums : ∀ groups →
  sumUnits (expandRow groups) ≡ aggregateRow groups
selectedIncidencesEqualBlockSums [] = refl
selectedIncidencesEqualBlockSums ((b , ws) ∷ rest) =
  trans (sumAppend (markGroup b ws) (expandRow rest))
    (cong₂ _+_ (groupSum b ws) (selectedIncidencesEqualBlockSums rest))

-- Both positive and negative channels use this same exact source sum.
-- Equality of a net signed sum does not inhabit the two separate laws.


-- Reuse the existing adaptive fidelity owner, on exact nonnegative
-- shifted integer threshold intervals. No assumption of an IEEE bound.
import DASHI.Core.AdaptiveFidelityConsumerMarginExact as Fidelity

module SpikeMargin (threshold : Nat) where
  firesAt : Nat → Nat → Bool
  firesAt zero x = true
  firesAt (suc t) zero = false
  firesAt (suc t) (suc x) = firesAt t x

  firesAbove : ∀ {t x} → t ≤ x → firesAt t x ≡ true
  firesAbove z≤n = refl
  firesAbove (s≤s p) = firesAbove p

  firesBelow : ∀ {t x} → x < t → firesAt t x ≡ false
  firesBelow {x = zero} (s≤s p) = refl
  firesBelow {x = suc x} (s≤s p) = firesBelow p

  record PaidInterval (center actual : Nat) : Set where
    constructor paidInterval
    field
      lo hi : Nat
      centerLower : lo ≤ center
      centerUpper : center ≤ hi
      actualLower : lo ≤ actual
      actualUpper : actual ≤ hi
      separated : (hi < threshold) ⊎ (threshold ≤ lo)

  sameDecision : ∀ {center actual} → PaidInterval center actual →
    firesAt threshold center ≡ firesAt threshold actual
  sameDecision (paidInterval lo hi cl cu al au (inj₁ below)) =
    trans (firesBelow (≤-trans (s≤s cu) below))
      (sym (firesBelow (≤-trans (s≤s au) below)))
  sameDecision (paidInterval lo hi cl cu al au (inj₂ above)) =
    trans (firesAbove (≤-trans above cl))
      (sym (firesAbove (≤-trans above al)))

  consumer : Fidelity.ConsumerDecisionMargin (firesAt threshold)
  consumer = Fidelity.consumerDecisionMargin PaidInterval sameDecision
    "common exact shifted threshold interval"

-- A finite active word of nonnegative error bounds may be aggregated
-- without widening it to the full source support.
boundedSum : (xs ys : List Nat) →
  Set
boundedSum [] [] = ⊤
boundedSum (x ∷ xs) (y ∷ ys) = (x ≤ y) × boundedSum xs ys
boundedSum _ _ = ⊥

sumMonotone : ∀ xs ys → boundedSum xs ys → sumUnits xs ≤ sumUnits ys
sumMonotone [] [] p = z≤n
sumMonotone [] (_ ∷ _) ()
sumMonotone (_ ∷ _) [] ()
sumMonotone (x ∷ xs) (y ∷ ys) (p , ps) =
  +-mono-≤ p (sumMonotone xs ys ps)

-- Actual real-valued synaptic/voltage radius recurrence and outward
-- floating-point instantiation must be supplied by the source model.


-- Paid-event local reopening: the affine current-based neuron can be
-- reconstructed without rerunning the full graph. The tick word carries
-- the actual center incidence, signed local incidence residual, identical
-- sensory drive and already paid keep/reset bit. No threshold is decided
-- here; the preceding margin theorem is the source of the common word.
module PaidCurrentResidual (A : Set)
  (zeroA : A) (plus : A → A → A)
  (assoc : ∀ x y z → plus (plus x y) z ≡ plus x (plus y z))
  (comm : ∀ x y → plus x y ≡ plus y x)
  (zeroPlus : plus zeroA zeroA ≡ zeroA)
  (a b k : A → A)
  (aLinear : ∀ x y → a (plus x y) ≡ plus (a x) (a y))
  (bLinear : ∀ x y → b (plus x y) ≡ plus (b x) (b y))
  (kLinear : ∀ x y → k (plus x y) ≡ plus (k x) (k y)) where

  exchange : ∀ x y z → plus (plus x y) z ≡ plus (plus x z) y
  exchange x y z = trans (assoc x y z)
    (trans (cong (plus x) (comm y z)) (sym (assoc x z y)))

  interchange : ∀ x y z w →
    plus (plus x y) (plus z w) ≡ plus (plus x z) (plus y w)
  interchange x y z w =
    trans (sym (assoc (plus x y) z w))
      (trans (cong (λ q → plus q w) (exchange x y z))
        (assoc (plus x z) y w))

  record Local : Set where
    constructor local
    field v g : A

  record Tick : Set where
    constructor tick
    field incidence defect drive : A
          keep : Bool

  combine : Local → Local → Local
  combine (local v g) (local dv dg) = local (plus v dv) (plus g dg)

  mask : Bool → A → A
  mask false x = zeroA
  mask true x = x

  maskLinear : ∀ keep x y →
    mask keep (plus x y) ≡ plus (mask keep x) (mask keep y)
  maskLinear false x y = sym zeroPlus
  maskLinear true x y = refl

  centerStep : Local → Tick → Local
  centerStep (local v g) (tick i d u p) =
    local (mask p (plus (plus (a v) (k (plus g i))) u))
      (b (plus g i))

  residualStep : Local → Tick → Local
  residualStep (local v g) (tick i d u p) =
    local (mask p (plus (a v) (k (plus g d)))) (b (plus g d))

  fineStep : Local → Tick → Local
  fineStep (local v g) (tick i d u p) =
    local (mask p (plus (plus (a v) (k (plus g (plus i d)))) u))
      (b (plus g (plus i d)))

  voltageSplit : ∀ v dv g dg i d u →
    plus (plus (a (plus v dv)) (k (plus (plus g dg) (plus i d)))) u ≡
    plus (plus (plus (a v) (k (plus g i))) u)
      (plus (a dv) (k (plus dg d)))
  voltageSplit v dv g dg i d u
    rewrite aLinear v dv | interchange g dg i d |
      kLinear (plus g i) (plus dg d) |
      interchange (a v) (a dv) (k (plus g i)) (k (plus dg d)) =
      exchange (plus (a v) (k (plus g i))) (plus (a dv) (k (plus dg d))) u

  stepSplit : ∀ x r w →
    fineStep (combine x r) w ≡ combine (centerStep x w) (residualStep r w)
  stepSplit (local v g) (local dv dg) (tick i d u p) =
    cong₂ local
      (trans (cong (mask p) (voltageSplit v dv g dg i d u))
        (maskLinear p (plus (plus (a v) (k (plus g i))) u)
          (plus (a dv) (k (plus dg d)))))
      (trans (cong b (interchange g dg i d)) (bLinear (plus g i) (plus dg d)))

  -- Reuse the existing finite trajectory carrier, and allow a carried
  -- residual at a checkpoint. Zero residual is the source-reset instance.
  reopenWord : ∀ x r word →
    T.run fineStep (combine x r) word ≡
      combine (T.run centerStep x word) (T.run residualStep r word)
  reopenWord x r T.done = refl
  reopenWord x r (T.more w rest) =
    trans (cong (λ z → T.run fineStep z rest) (stepSplit x r w))
      (reopenWord (centerStep x w) (residualStep r w) rest)

-- This closes the affine algebra conditional on the actual paid common
-- event word and linear scalar operators. No theorem of arbitrary
-- nonlinear conductance state reconstruction or IEEE equality follows.
