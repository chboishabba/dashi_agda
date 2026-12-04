module DASHI.Interop.PointedJAndBellConsumerSeparationExact where

-- Actual SSP15 pointed carrier, existing decimal complement chart and
-- existing Bell equality-pattern consumer. Separate quotient actions.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Product using (_,_)
open import Data.Empty using (⊥)
import Base369 as Base
import DASHI.Cognition.RecursiveFibreTower as Tower
import DASHI.Biology.SSP15NineObserverAtlasExact as P
import DASHI.Biology.NonaryCompletionPhaseQuotientExact as J
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as A
import DASHI.Reasoning.DialecticXYInteractionZTransportExact as XY
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Cube
import DASHI.Statistics.ZipfThreeDrawEqualityPatternFactorExact as Bell
import DASHI.Core.ConsumerDescentMinimalObserverExact as C

PointedEleven : Set
PointedEleven = P.PointedSignedCarrier J.ComplementMode5

point : Maybe J.DecimalCompletionState → PointedEleven
point nothing = P.distinguishedObserver
point (just j) with J.encodeModePhase j
... | m , p = P.signedPoint m p

unpoint : PointedEleven → Maybe J.DecimalCompletionState
unpoint P.distinguishedObserver = nothing
unpoint (P.signedPoint m p) = just (J.decodeModePhase (m , p))

unpointPoint : (x : Maybe J.DecimalCompletionState) → unpoint (point x) ≡ x
unpointPoint nothing = refl
unpointPoint (just J.d0) = refl
unpointPoint (just J.d1) = refl
unpointPoint (just J.d2) = refl
unpointPoint (just J.d3) = refl
unpointPoint (just J.d4) = refl
unpointPoint (just J.d5) = refl
unpointPoint (just J.d6) = refl
unpointPoint (just J.d7) = refl
unpointPoint (just J.d8) = refl
unpointPoint (just J.j9) = refl

pointUnpoint : (x : PointedEleven) → point (unpoint x) ≡ x
pointUnpoint P.distinguishedObserver = refl
pointUnpoint (P.signedPoint J.mode09 J.directPhase) = refl
pointUnpoint (P.signedPoint J.mode09 J.counterPhase) = refl
pointUnpoint (P.signedPoint J.mode18 J.directPhase) = refl
pointUnpoint (P.signedPoint J.mode18 J.counterPhase) = refl
pointUnpoint (P.signedPoint J.mode27 J.directPhase) = refl
pointUnpoint (P.signedPoint J.mode27 J.counterPhase) = refl
pointUnpoint (P.signedPoint J.mode36 J.directPhase) = refl
pointUnpoint (P.signedPoint J.mode36 J.counterPhase) = refl
pointUnpoint (P.signedPoint J.mode45 J.directPhase) = refl
pointUnpoint (P.signedPoint J.mode45 J.counterPhase) = refl

flip : PointedEleven → PointedEleven
flip P.distinguishedObserver = P.distinguishedObserver
flip (P.signedPoint m p) = P.signedPoint m (J.flipBinaryPhase p)

complement : Maybe J.DecimalCompletionState → Maybe J.DecimalCompletionState
complement nothing = nothing
complement (just j) = just (J.complementState j)

pointCommutes : (x : Maybe J.DecimalCompletionState) → point (complement x) ≡ flip (point x)
pointCommutes nothing = refl
pointCommutes (just J.d0) = refl
pointCommutes (just J.d1) = refl
pointCommutes (just J.d2) = refl
pointCommutes (just J.d3) = refl
pointCommutes (just J.d4) = refl
pointCommutes (just J.d5) = refl
pointCommutes (just J.d6) = refl
pointCommutes (just J.d7) = refl
pointCommutes (just J.d8) = refl
pointCommutes (just J.j9) = refl

-- Use the actual encounter chart: forget Z only, then use the original
-- plane antipodal observer. Bell is a different observer on the SAME
-- 27-code. Neither refines the other.
planeObserver : Tower.LevelTwoCode → A.AntipodalClass9
planeObserver x with XY.toCanonicalCube (XY.fromCanonicalComparison27 x)
... | Cube.ternary27Point a b c = A.classifyAntipodal9 a b

planeCannotSupplyBell : C.FactorsThrough planeObserver Bell.equalityPattern → ⊥
planeCannotSupplyBell = C.nonDescentWitnessBlocksFactorization
  (C.consumerNonDescentWitness
    (Base.tri-low , (Base.tri-low , Base.tri-low))
    (Base.tri-low , (Base.tri-low , Base.tri-mid))
    refl (λ ()))

bellCannotSupplyPlane : C.FactorsThrough Bell.equalityPattern planeObserver → ⊥
bellCannotSupplyPlane = C.nonDescentWitnessBlocksFactorization
  (C.consumerNonDescentWitness
    (Base.tri-low , (Base.tri-low , Base.tri-low))
    (Base.tri-mid , (Base.tri-mid , Base.tri-mid))
    refl (λ ()))
