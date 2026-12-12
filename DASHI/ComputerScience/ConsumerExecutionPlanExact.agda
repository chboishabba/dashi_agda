module DASHI.ComputerScience.ConsumerExecutionPlanExact where

-- Application weld: compose the existing one-step observation calculus
-- through a sequence of DIFFERENT typed surfaces. Classical simulation
-- relations and abstraction refinement are prior art.
-- The supplied maps must be implemented and charged separately; this
-- theorem neither discovers an affordable map nor solves a recovery task.
open import DASHI.Core.Prelude
import DASHI.Core.TopDownObservationCalculusExact as T
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R

module Execution (X : Set) where

  -- Each constructor owns one original transition, one surface
  -- transition, and the exact commuting square. A change of chart
  -- never silently changes the original state.
  data Plan : ∀ {A B : Set} → (X → A) → (X → B) → Set₁ where
    finish : ∀ {A : Set} {p : X → A} → Plan p p
    advance : ∀ {A M B : Set} {p : X → A} {q : X → M} {r : X → B} →
      (fine : X → X) → (coarse : A → M) →
      (∀ x → q (fine x) ≡ coarse (p x)) →
      Plan q r → Plan p r

  fineRun : ∀ {A B : Set} {p : X → A} {q : X → B} →
    Plan p q → X → X
  fineRun finish x = x
  fineRun (advance fine coarse commute rest) x =
    fineRun rest (fine x)

  coarseRun : ∀ {A B : Set} {p : X → A} {q : X → B} →
    Plan p q → A → B
  coarseRun finish a = a
  coarseRun (advance fine coarse commute rest) a =
    coarseRun rest (coarse a)

  commuteRun : ∀ {A B : Set} {p : X → A} {q : X → B}
    (plan : Plan p q) x →
    q (fineRun plan x) ≡ coarseRun plan (p x)
  commuteRun finish x = refl
  commuteRun (advance fine coarse commute rest) x =
    trans (commuteRun rest (fine x))
      (cong (coarseRun rest) (commute x))

  -- Existing fixed-surface one-step authority is a special case.
  prependDescended : ∀ {A B : Set} {p : X → A} {q : X → B}
    {step : X → X} →
    T.OperationDescendsThrough p step → Plan p q → Plan p q
  prependDescended {step = step} descent rest =
    advance step (T.surfaceStep descent) (T.commutes descent) rest

  terminal : ∀ {A B Y : Set} {p : X → A} {q : X → B}
    (plan : Plan p q) (consume : B → Y) x →
    consume (q (fineRun plan x)) ≡ consume (coarseRun plan (p x))
  terminal plan consume x = cong consume (commuteRun plan x)

  -- Reuse the existing ConsumerSufficient predicate, not a new notion
  -- of adequacy. The output itself may be a law, not a sampled outcome.
  sufficient : ∀ {A B Y : Set} {p : X → A} {q : X → B}
    (plan : Plan p q) (consume : B → Y) →
    R.ConsumerSufficient p (λ x → consume (q (fineRun plan x)))
  sufficient plan consume x y equal =
    trans (terminal plan consume x)
      (trans (cong (λ a → consume (coarseRun plan a)) equal)
        (sym (terminal plan consume y)))

  -- Converse: an actual terminal collision forbids any such plan
  -- from the proposed initial projection. A larger code is needed
  -- only when the declared consumer actually distinguishes the pair.
  collisionBlocksPlan : ∀ {A B Y : Set} {p : X → A} {q : X → B}
    (plan : Plan p q) (consume : B → Y) →
    R.ConsumerRelevantCollision p (λ x → consume (q (fineRun plan x))) → ⊥
  collisionBlocksPlan plan consume collision =
    R.coarseCollisionBlocksSufficiency collision (sufficient plan consume)

  appendPlan : ∀ {A B C : Set} {p : X → A} {q : X → B} {r : X → C} →
    Plan p q → Plan q r → Plan p r
  appendPlan finish next = next
  appendPlan (advance fine coarse commute rest) next =
    advance fine coarse commute (appendPlan rest next)

  fineAppend : ∀ {A B C : Set} {p : X → A} {q : X → B} {r : X → C}
    (first : Plan p q) (second : Plan q r) x →
    fineRun (appendPlan first second) x ≡ fineRun second (fineRun first x)
  fineAppend finish second x = refl
  fineAppend (advance fine coarse commute rest) second x =
    fineAppend rest second (fine x)

  coarseAppend : ∀ {A B C : Set} {p : X → A} {q : X → B} {r : X → C}
    (first : Plan p q) (second : Plan q r) a →
    coarseRun (appendPlan first second) a ≡
      coarseRun second (coarseRun first a)
  coarseAppend finish second a = refl
  coarseAppend (advance fine coarse commute rest) second a =
    coarseAppend rest second (coarse a)

  -- Counts only stage occurrences, not the work hidden in a stage.
  stages : ∀ {A B : Set} {p : X → A} {q : X → B} → Plan p q → Nat
  stages finish = zero
  stages (advance fine coarse commute rest) = suc (stages rest)

  stagesAppend : ∀ {A B C : Set} {p : X → A} {q : X → B} {r : X → C}
    (first : Plan p q) (second : Plan q r) →
    stages (appendPlan first second) ≡ stages first + stages second
  stagesAppend finish second = refl
  stagesAppend (advance fine coarse commute rest) second =
    cong suc (stagesAppend rest second)
