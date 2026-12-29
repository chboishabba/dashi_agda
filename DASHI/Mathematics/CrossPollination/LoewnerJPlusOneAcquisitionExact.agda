module DASHI.Mathematics.CrossPollination.LoewnerJPlusOneAcquisitionExact where

-- JMD/DASHI: original directional observation and BIDI fibre owners.
-- Actual exact rational acquisition, and quantitative Bishop receiver
-- on the chart-adapted opposed observations. No semantic identity of
-- chart depth with physical time. Source-written, kernel pending.

open import DASHI.Core.Prelude using (_≡_; refl; sym; trans; cong; _×_; _,_; proj₁; proj₂; ⊥; ⊤; tt)
import DASHI.Core.BidiResidualApproximationExact as B
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Foundations.JChartSuccessorBoundary as J
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as P
import DASHI.Mathematics.CrossPollination.LoewnerPleccativeResidualExact as L
import DASHI.Mathematics.CrossPollination.LoewnerIntersectionalFutureExact as F
import DASHI.Mathematics.CrossPollination.LoewnerBishopDirectionalObserverExact as R
import Real as Real
import RealProperties as RP

prior : B.ResidualFibre E.Eisenstein
prior _ = ⊤

first : E.Eisenstein → B.ResidualFibre E.Eisenstein
first u = B.MeasuredFibre prior P.coarse u

second : E.Eisenstein → E.Eisenstein → B.ResidualFibre E.Eisenstein
second u v = B.TwoMeasurementFibre prior P.coarse u L.antiFuture v

retainsPriorObservation : ∀ u v → B.FibreRefines (second u v) (first u)
retainsPriorObservation u v = B.twoMeasurementsRefineFirst prior P.coarse u L.antiFuture v

-- The original actual collision: the first acquisition does not close
-- even the opposed observation consumer.
firstDoesNotCloseOpposed : B.PointIdentifies (first (P.coarse (D.left L.antiCollision))) L.antiFuture → ⊥
firstDoesNotCloseOpposed closed =
  D.differentOutcome L.antiCollision
    (closed (D.left L.antiCollision) (D.right L.antiCollision)
      (tt , refl) (tt , sym (D.sameSurface L.antiCollision)))

secondClosesEveryConsumer : ∀ {Y : Set} u v (q : E.Eisenstein → Y) →
  B.PointIdentifies (second u v) q
secondClosesEveryConsumer u v q x y (_ , (a , b)) (_ , (c , d)) =
  cong q (F.antiPairSeparating x y
    (congPair (trans a (sym c)) (trans b (sym d))))
  where
  congPair : ∀ {a b c d : E.Eisenstein} → a ≡ c → b ≡ d →
    (a , b) ≡ (c , d)
  congPair refl refl = refl

record AcquiredPair : Set where
  constructor acquiredPair
  field
    origin : J.ChartIndex
    present opposed : E.Eisenstein

successor : AcquiredPair → J.ChartIndex
successor h = J.nextChart (AcquiredPair.origin h)

retainedFibre : AcquiredPair → B.ResidualFibre E.Eisenstein
retainedFibre h = second (AcquiredPair.present h) (AcquiredPair.opposed h)

-- Bounded observations on Bishop semantic values, not equality of codes.
distance : Real.ℝ → Real.ℝ → Real.ℝ
distance x y = Real.∣ Real._-_ x y ∣

triangle : ∀ a b c →
  Real._≤_ (distance a c) (Real._+_ (distance a b) (distance b c))
triangle a b c =
  RP.≤-respˡ-≃
    (RP.∣-∣-cong
      (let open RP.ℝ-Solver in
       solve 3 (λ x y z → (x ⊖ y) ⊕ (y ⊖ z) ⊜ x ⊖ z)
         RP.≃-refl a b c))
    (RP.∣x+y∣≤∣x∣+∣y∣ (Real._-_ a b) (Real._-_ b c))

differenceBound : ∀ a b c d →
  Real._≤_ (distance (Real._-_ a b) (Real._-_ c d))
    (Real._+_ (distance a c) (distance b d))
differenceBound a b c d =
  RP.≤-respʳ-≃
    (RP.+-cong RP.≃-refl (RP.∣x-y∣≃∣y-x∣ d b))
    (RP.≤-respˡ-≃
      (RP.∣-∣-cong
        (let open RP.ℝ-Solver in
         solve 4 (λ x y z w → (x ⊖ z) ⊕ (w ⊖ y) ⊜ (x ⊖ y) ⊖ (z ⊖ w))
           RP.≃-refl a b c d))
      (RP.∣x+y∣≤∣x∣+∣y∣ (Real._-_ a c) (Real._-_ d b)))

Near : R.Coeff → R.Coeff → Real.ℝ → Set
Near (a , b) (c , d) e =
  Real._≤_ (distance a c) e × Real._≤_ (distance b d) e

boundedSubtract : ∀ {a b c d e f} →
  Near a c e → Near b d f → Near (R.sub a b) (R.sub c d) (Real._+_ e f)
boundedSubtract {a₁ , a₂} {b₁ , b₂} {c₁ , c₂} {d₁ , d₂} (p , q) (r , s) =
  RP.≤-trans (differenceBound a₁ b₁ c₁ d₁) (RP.+-mono-≤ p r) ,
  RP.≤-trans (differenceBound a₂ b₂ c₂ d₂) (RP.+-mono-≤ q s)

nearTransportLeft : ∀ {a b c e} → R._≈_ a b → Near a c e → Near b c e
nearTransportLeft (p , q) (r , s) =
  RP.≤-respˡ-≃ (RP.∣-∣-cong (RP.+-cong p RP.≃-refl)) r ,
  RP.≤-respˡ-≃ (RP.∣-∣-cong (RP.+-cong q RP.≃-refl)) s

-- Opposed normalized measured values u,v determine a bounded estimate
-- u-v with coordinatewise error <= e+f, not exact identification.
boundedReadback : ∀ x u v e f →
  Near (R.observe x) u e → Near (R.observe (R.anti x)) v f →
  Near x (R.sub u v) (Real._+_ e f)
boundedReadback x u v e f p q =
  nearTransportLeft (R.antipodalExact x) (boundedSubtract p q)

boundedFirst : R.Coeff → Real.ℝ → B.ResidualFibre R.Coeff
boundedFirst u e x = Near (R.observe x) u e

boundedSecond : R.Coeff → R.Coeff → Real.ℝ → Real.ℝ → B.ResidualFibre R.Coeff
boundedSecond u v e f x = boundedFirst u e x × Near (R.observe (R.anti x)) v f

boundedRetainsHistory : ∀ u v e f → B.FibreRefines (boundedSecond u v e f) (boundedFirst u e)
boundedRetainsHistory u v e f x evidence = proj₁ evidence

boundedReceiver : ∀ u v e f → B.FibreRefines (boundedSecond u v e f)
  (λ x → Near x (R.sub u v) (Real._+_ e f))
boundedReceiver u v e f x (p , q) = boundedReadback x u v e f p q

-- Exact chart-adapted identity holds on normalized opposed readings.
-- Physical four-probe derivative estimates are a separate analytic
-- producer; this receiver does not silently assume their equivalence.
