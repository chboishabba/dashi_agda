module DASHI.Physics.Motors.SmithFilsingerHistorySmoothingSemanticsExact where

-- Same-map smoothing-first proof; reuse the YM quantitative metric triangle
-- and invariant-ball owners. No ultrametric or externally chosen Set proof.
-- Analytic leaves are actual map inequalities on one continuous history
-- carrier. The interval/ODE interpretation of these leaves is still needed.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (subst; cong; cong₂; sym; trans)
import DASHI.Physics.YangMills.BalabanClayGate4QuantitativeImplicitFunctionCommonExact as Q
import DASHI.Physics.YangMills.BalabanClayGate4QuantitativeContractionBallConstructionExact as B

iterate : {X : Set} → (X → X) → Nat → X → X
iterate f zero x = x
iterate f (suc n) x = f (iterate f n x)

module History {X Scalar : Set} (triangle : B.MetricTriangleBudget X Scalar) where
  metric = B.metric triangle
  d = Q.distance metric
  mul = Q.multiply metric
  add = B.add triangle
  le = Q.LessEqual metric

  -- Algebra needed to move the common input norm outside the error recurrence.
  record ScalarLaws : Set where
    field
      mulMono : ∀ {a b c e} → le a b → le c e → le (mul a c) (mul b e)
      assoc : ∀ a b c → mul (mul a b) c ≡ mul a (mul b c)
      distrib : ∀ a b c → mul (add a b) c ≡ add (mul a c) (mul b c)

  record SmoothingData : Set where
    field
      centre : X
      exactReturn sectionReturn project : X → X
      g e u : Scalar
      profile : Nat → Scalar
      -- T is Lipschitz on the entire linear compatible history carrier.
      exactLipschitz : ∀ x y →
        le (d (exactReturn x) (exactReturn y)) (mul g (d x y))
      firstReturnBound : ∀ x →
        le (d (project (exactReturn x)) centre) (mul g (d x centre))
      firstSmoothing : ∀ x →
        le (d (exactReturn x) (project (exactReturn x))) (mul e (d x centre))
      -- Only the finite-section orbit is used here. No uniform interpolation
      -- of an arbitrary continuous initial history is assumed.
      sectionPowerBound : ∀ j x →
        le (d (iterate sectionReturn j (project (exactReturn x))) centre)
           (mul (profile j) (d (project (exactReturn x)) centre))
      sectionStepGap : ∀ j x →
        le (d (exactReturn (iterate sectionReturn j (project (exactReturn x))))
              (sectionReturn (iterate sectionReturn j (project (exactReturn x)))))
           (mul (add e u)
                (d (iterate sectionReturn j (project (exactReturn x))) centre))

  module Comparison (laws : ScalarLaws) (w : SmoothingData) where
    open SmoothingData w
    open ScalarLaws laws

    errorFactor : Nat → Scalar
    errorFactor zero = e
    errorFactor (suc j) =
      add (mul g (errorFactor j)) (mul (add e u) (mul (profile j) g))

    finiteFactor : Nat → Scalar
    finiteFactor j = mul (profile j) g

    returnFactor : Nat → Scalar
    returnFactor j = add (errorFactor j) (finiteFactor j)

    exact : Nat → X → X
    exact j x = iterate exactReturn j (exactReturn x)

    approx : Nat → X → X
    approx j x = iterate sectionReturn j (project (exactReturn x))

    finiteBound : ∀ j x → le (d (approx j x) centre) (mul (finiteFactor j) (d x centre))
    finiteBound j x = Q.transitive metric (sectionPowerBound j x)
      (subst (λ upper → le (mul (profile j) (d (project (exactReturn x)) centre)) upper)
        (sym (assoc (profile j) g (d x centre)))
        (mulMono (Q.reflexive metric (profile j)) (firstReturnBound x)))

    errorBound : ∀ j x → le (d (exact j x) (approx j x)) (mul (errorFactor j) (d x centre))
    errorBound zero x = firstSmoothing x
    errorBound (suc j) x =
      Q.transitive metric
        (B.distanceTriangle triangle (exactReturn (exact j x))
          (exactReturn (approx j x)) (sectionReturn (approx j x)))
        (Q.transitive metric
          (B.addMonotone triangle
            (Q.transitive metric (exactLipschitz (exact j x) (approx j x))
              (mulMono (Q.reflexive metric g) (errorBound j x)))
            (Q.transitive metric (sectionStepGap j x)
              (mulMono (Q.reflexive metric (add e u)) (finiteBound j x))))
          (subst (λ upper → le
              (add (mul g (mul (errorFactor j) (d x centre)))
                   (mul (add e u) (mul (finiteFactor j) (d x centre)))) upper)
            (sym
              (trans
                (distrib (mul g (errorFactor j)) (mul (add e u) (finiteFactor j)) (d x centre))
                (cong₂ add
                  (assoc g (errorFactor j) (d x centre))
                  (assoc (add e u) (finiteFactor j) (d x centre)))))
            (Q.reflexive metric _)))

    -- T^(j+1) acts first on the full continuous input, then is compared
    -- with j finite powers. No unproved entire-history projection estimate.
    wholeReturnBound : ∀ j x →
      le (d (exact j x) centre) (mul (returnFactor j) (d x centre))
    wholeReturnBound j x = Q.transitive metric
      (B.distanceTriangle triangle (exact j x) (approx j x) centre)
      (Q.transitive metric (B.addMonotone triangle (errorBound j x) (finiteBound j x))
        (subst (λ upper → le
            (add (mul (errorFactor j) (d x centre)) (mul (finiteFactor j) (d x centre))) upper)
          (sym
            (distrib (errorFactor j) (finiteFactor j) (d x centre)))
          (Q.reflexive metric _)))

-- A known exact locked centre is already a fixed point; no appeal to
-- completeness or a Banach existence axiom is required for its uniqueness.
-- This consumes the SAME invariant return map and ball.
lockedCentreUnique :
  ∀ {X Scalar : Set} {metric : Q.QuantitativeMetricAlgebra X Scalar}
  (ball : Q.InvariantContractionBall metric) →
  Q.InBall ball (Q.centre ball) →
  Q.map ball (Q.centre ball) ≡ Q.centre ball →
  ∀ x → Q.InBall ball x → Q.map ball x ≡ x → x ≡ Q.centre ball
lockedCentreUnique ball centreIn centreFixed x xIn xFixed =
  Q.fixedPointUniqueInInvariantBall ball x (Q.centre ball) xIn centreIn xFixed centreFixed
