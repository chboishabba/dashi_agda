module DASHI.Interop.IndexedZeroPuncturedQuarterTurnConsumerExact where

-- Cross-owner adapter: original indexed phase, actual cube adjacency,
-- original consumer non-descent and finite imaginary quarter-turn.
-- Classical C4 action and signed graph cover; no physical evolution claim.
-- Source written; native kernel acceptance pending.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
import DASHI.Analysis.RHGRHIndexedZeroZetaPhaseResidualWeldExact as Z
import DASHI.Analysis.RHGRHIndexedZeroZetaTransitionSquareExact as Step
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Foundations.SSPTritCarrier as T
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as A
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Cube
import DASHI.Unified.Hyperfabric27MinusOneAntipodalSameCarrierCutExact as Native
import DASHI.Unified.HyperfabricPunctured27Projective13OrientationExact as PG
import DASHI.Physics.YangMills.YMClayVoyagerImaginaryC3DimensionBidiExact as I

Frame : Set
Frame = Z.IndexedZeroPhaseFrame Nat Bool Nat

-- The source time advance preserves the hidden phase. Reading that phase
-- after the advance is a different consumer from merely observing zero.
nextPhase : Frame → Z.Mode
nextPhase f = Z.mode (Step.advanceOne f)

zeroFuturePhaseCollision :
  D.ConsumerNonDescentWitness Z.observedZero nextPhase
zeroFuturePhaseCollision =
  D.consumerNonDescentWitness
    Z.balancedObservedZeroWithZeta
    Z.balancedObservedZeroWithZetaSquared
    refl
    (λ ())

zeroCannotSupplyFuturePhase :
  D.FactorsThrough Z.observedZero nextPhase → ⊥
zeroCannotSupplyFuturePhase =
  D.nonDescentWitnessBlocksFactorization zeroFuturePhaseCollision

-- This is not a proof that the original coarse zero update itself is
-- nondeterministic: advanceOne preserves observedZero. It is a proof
-- that a later phase-sensitive consumer cannot use that zero alone.
zeroRemainsZero :
  Z.observedZero (Step.advanceOne Z.balancedObservedZeroWithZeta) ≡
  Z.observedZero (Step.advanceOne Z.balancedObservedZeroWithZetaSquared)
zeroRemainsZero = refl

-- Native spatial four-cycle lifts to a path ending at the antipode.
-- The last edge is transported from the original source edge by the
-- original antipode adjacency theorem. No synthetic graph relation.
liftLastEdge : Cube.HypervoxelAdjacent
  (Native.antipode (PG.representative PG.faceXYpm))
  (Native.antipode (PG.representative PG.axisX))
liftLastEdge =
  Native.antipodePreservesOriginalPathAdjacency PG.edgeFacePMAxisX

-- A same-axis, different-sign consumer collision at the endpoints.
axisReadout : Cube.Ternary27Point → Maybe PG.Axis13
axisReadout p with PG.encode p
... | nothing = nothing
... | just (a , b) = just a

orientationCollision : D.ConsumerNonDescentWitness axisReadout PG.encode
orientationCollision = D.consumerNonDescentWitness
  (PG.representative PG.axisX)
  (Native.antipode (PG.representative PG.axisX))
  refl (λ ())

axisCannotSupplyOrientation : D.FactorsThrough axisReadout PG.encode → ⊥
axisCannotSupplyOrientation =
  D.nonDescentWitnessBlocksFactorization orientationCollision


-- Extend original signed-axis imaginary action to the entire nine-sheet.
Plane : Set
Plane = T.SSPTrit × T.SSPTrit

turn : Plane → Plane
turn (x , y) = A.strictAntipode y , x

antipode2 : Plane → Plane
antipode2 (x , y) = A.strictAntipode x , A.strictAntipode y

turnSquared : (p : Plane) → turn (turn p) ≡ antipode2 p
turnSquared (x , y) = refl

turnFourth : (p : Plane) → turn (turn (turn (turn p))) ≡ p
turnFourth (x , y)
  rewrite A.strictAntipodeInvolutive x | A.strictAntipodeInvolutive y = refl

embedAxis : I.SignedAxis2 → Plane
embedAxis I.positiveX = T.sspPosOne , T.sspZero
embedAxis I.positiveY = T.sspZero , T.sspPosOne
embedAxis I.negativeX = T.sspNegOne , T.sspZero
embedAxis I.negativeY = T.sspZero , T.sspNegOne

originalQuarterTurnCommutes : (a : I.SignedAxis2) →
  turn (embedAxis a) ≡ embedAxis (I.quarterTurn a)
originalQuarterTurnCommutes I.positiveX = refl
originalQuarterTurnCommutes I.positiveY = refl
originalQuarterTurnCommutes I.negativeX = refl
originalQuarterTurnCommutes I.negativeY = refl

class5 : Plane → A.AntipodalClass9
class5 (x , y) = A.classifyAntipodal9 x y

class5HalfTurnInvariant : (p : Plane) → class5 (turn (turn p)) ≡ class5 p
class5HalfTurnInvariant (x , y) = A.antipodal9Invariant x y

data QuarterOrbit : Set where
  centre axial diagonal : QuarterOrbit

class3 : A.AntipodalClass9 → QuarterOrbit
class3 A.centre9 = centre
class3 A.firstAxis9 = axial
class3 A.secondAxis9 = axial
class3 A.sameSignDiagonal9 = diagonal
class3 A.oppositeSignDiagonal9 = diagonal

quarterInvariant : (p : Plane) → class3 (class5 (turn p)) ≡ class3 (class5 p)
quarterInvariant (T.sspNegOne , T.sspNegOne) = refl
quarterInvariant (T.sspNegOne , T.sspZero) = refl
quarterInvariant (T.sspNegOne , T.sspPosOne) = refl
quarterInvariant (T.sspZero , T.sspNegOne) = refl
quarterInvariant (T.sspZero , T.sspZero) = refl
quarterInvariant (T.sspZero , T.sspPosOne) = refl
quarterInvariant (T.sspPosOne , T.sspNegOne) = refl
quarterInvariant (T.sspPosOne , T.sspZero) = refl
quarterInvariant (T.sspPosOne , T.sspPosOne) = refl
