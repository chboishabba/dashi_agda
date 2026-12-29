module DASHI.Biology.SpikeEventSegmentExact where

open import DASHI.Core.Prelude using (_≡_; refl; cong)
open import DASHI.Biology.ConnectomeTrajectoryTransportExact using
  (Drives; done; more; run; append; segmentLaw)

-- Each E is the complete ordered emission group of one discrete tick.
-- S must include membrane, synaptic, refractory and delayed event state
-- (and the clock). No claim that an arbitrary compressed S suffices.
module EventRun (S U E : Set) (step : S → U → S)
  (emit : S → U → E) where

  events : S → Drives U → Drives E
  events s done = done
  events s (more u us) = more (emit s u) (events (step s u) us)

  emissionSegment : (s : S) (xs ys : Drives U) →
    events s (append xs ys) ≡
    append (events s xs) (events (run step s xs) ys)
  emissionSegment s done ys = refl
  emissionSegment s (more u xs) ys =
    cong (more (emit s u)) (emissionSegment (step s u) xs ys)

  stateSegment : (s : S) (xs ys : Drives U) →
    run step s (append xs ys) ≡ run step (run step s xs) ys
  stateSegment = segmentLaw step

-- Conditional deterministic discrete replay; native floating-point atomic
-- addition order, graph/port identity, numerical threshold margins and
-- actual state serialization must be paid separately.
