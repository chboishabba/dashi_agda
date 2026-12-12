module DASHI.Mathematics.CrossPollination.PolySignBoundaryPhaseHistoryExact where

-- Concrete reuse of the original trialectic phase groupoid, depth wheel,
-- ordered path holonomy, and compatible resolution histories. Not a new
-- phase algebra, physical Wilson loop, or infinite parity operation.
-- Johl Brown / DASHI synthesis; source written, kernel pending.

open import DASHI.Core.Prelude using
  (Nat; zero; suc; _≡_; refl; cong; sym; trans; ⊥)
open import Data.Vec.Base using (Vec; []; _∷_)
import Base369 as Base
import DASHI.Foundations.Base369TriTruthField as F
import DASHI.Foundations.StratifiedResolutionTowerExact as Tower
import DASHI.Mathematics.Topology.AlexanderHornedNativeBalancedTernaryEndTowerExact as End
import DASHI.Physics.Closure.SSPPrimeLane369DepthWheelCantorBridge as Wheel
import DASHI.Physics.YangMills.CompactLieGroupCore as Group
import DASHI.Physics.YangMills.CompactLieLatticeGauge as Gauge
import DASHI.Foundations.RelationalStageTwelveGrothendieckExtensionExact as Site
import DASHI.Reasoning.TrialecticGrothendieckCellPresheafExact as Presheaf
import DASHI.Reasoning.TrialecticWavePhaseGroupoidPresheafExact as Phase
import DASHI.Mathematics.CrossPollination.PolySignWaveDepthTransportExact as Wave
import DASHI.Biology.EisensteinNineRingInterferenceExact as E

T : Set
T = Base.TriTruth

Stream : Set
Stream = Nat → T

charge : T → Stream → Stream
charge q x zero = q
charge q x (suc n) = F.triAdd (charge q x n) (x n)

difference : T → T → T
difference a b = F.triAdd (F.triNeg a) b

differenceAfterStep : ∀ a b → difference a (F.triAdd a b) ≡ b
differenceAfterStep a b =
  trans (F.triAdd-assoc (F.triNeg a) a b)
    (trans (cong (λ z → F.triAdd z b) (F.triAdd-inverseˡ a))
           (F.triAdd-identityˡ b))

stepAfterDifference : ∀ a b → F.triAdd a (difference a b) ≡ b
stepAfterDifference a b =
  trans (F.triAdd-assoc a (F.triNeg a) b)
    (trans (cong (λ z → F.triAdd z b) (F.triAdd-inverseʳ a))
           (F.triAdd-identityˡ b))

increments : Stream → Stream
increments q n = difference (q n) (q (suc n))

incrementsRoundTrip : ∀ q x n → increments (charge q x) n ≡ x n
incrementsRoundTrip q x n = differenceAfterStep (charge q x n) (x n)

chargeRoundTrip : ∀ q n → charge (q zero) (increments q) n ≡ q n
chargeRoundTrip q zero = refl
chargeRoundTrip q (suc n) =
  trans (cong (λ a → F.triAdd a (increments q n)) (chargeRoundTrip q n))
        (stepAfterDifference (q n) (q (suc n)))

-- The original coherent tower stores ALL boundary phases, not the terminal
-- charge alone. Level n has n+1 phases including the marked initial phase.
boundaryTower : Tower.ResolutionTower
boundaryTower = record
  { Carrier = λ n → Vec T (suc n)
  ; project = End.dropLast
  }

BoundaryHistory : Set₁
BoundaryHistory = Tower.InverseLimitPoint boundaryTower

prefix : Stream → (n : Nat) → Vec T (suc n)
prefix q zero = q zero ∷ []
prefix q (suc n) = End.snoc (prefix q n) (q (suc n))

asHistory : Stream → BoundaryHistory
asHistory q = Tower.inverseLimitPoint (prefix q)
  (λ n → End.dropLastSnoc (prefix q n) (q (suc n)))

last : ∀ {n} → Vec T (suc n) → T
last (a ∷ []) = a
last (a ∷ b ∷ xs) = last (b ∷ xs)

lastSnoc : ∀ {n} (xs : Vec T n) a → last (End.snoc xs a) ≡ a
lastSnoc [] a = refl
lastSnoc (x ∷ []) a = refl
lastSnoc (x ∷ y ∷ xs) a = lastSnoc (y ∷ xs) a

rejoin : ∀ {n} (xs : Vec T (suc n)) →
  End.snoc (End.dropLast xs) (last xs) ≡ xs
rejoin (a ∷ []) = refl
rejoin (a ∷ b ∷ xs) = cong (a ∷_) (rejoin (b ∷ xs))

asStream : BoundaryHistory → Stream
asStream h n = last (Tower.atResolution h n)

streamReadback : ∀ q n → asStream (asHistory q) n ≡ q n
streamReadback q zero = refl
streamReadback q (suc n) = lastSnoc (prefix q n) (q (suc n))

historyReadback : ∀ h n →
  Tower.atResolution (asHistory (asStream h)) n ≡ Tower.atResolution h n
historyReadback h zero with Tower.atResolution h zero
... | a ∷ [] = refl
historyReadback h (suc n) =
  trans (cong (λ xs → End.snoc xs (asStream h (suc n))) (historyReadback h n))
    (trans
      (cong (λ xs → End.snoc xs (asStream h (suc n))) (sym (Tower.coherent h n)))
      (rejoin (Tower.atResolution h (suc n))))

-- Original period-three wheel is the constant-unit increment restriction.
wheelLabel : Wheel.DepthWheelPhase → T
wheelLabel Wheel.phase-0 = Base.tri-low
wheelLabel Wheel.phase-1 = Base.tri-mid
wheelLabel Wheel.phase-2 = Base.tri-high

wheelStep : ∀ p →
  wheelLabel (Wheel.nextDepthWheelPhase p) ≡ F.triAdd (wheelLabel p) F.triOne
wheelStep Wheel.phase-0 = refl
wheelStep Wheel.phase-1 = refl
wheelStep Wheel.phase-2 = refl

constantUnit : Stream
constantUnit _ = F.triOne

wheelAgreement : ∀ n →
  charge F.triZero constantUnit n ≡ wheelLabel (Wheel.depthWheelPhase n)
wheelAgreement zero = refl
wheelAgreement (suc n) =
  trans (cong (λ a → F.triAdd a F.triOne) (wheelAgreement n))
        (sym (wheelStep (Wheel.depthWheelPhase n)))

unitNeverFixed : ∀ q → F.triAdd q F.triOne ≡ q → ⊥
unitNeverFixed Base.tri-low ()
unitNeverFixed Base.tri-mid ()
unitNeverFixed Base.tri-high ()

unitHistoryNeverStationary : ∀ n →
  charge F.triZero constantUnit (suc n) ≡ charge F.triZero constantUnit n → ⊥
unitHistoryNeverStationary n = unitNeverFixed (charge F.triZero constantUnit n)

-- Reuse the actual phase-labelled automorphisms of an ORIGINAL edge section.
-- These are endomorphisms in the existing site groupoid, not a new site.
module SiteWalk (v : Presheaf.Section Site.edgeAB) where
  Hom : Set
  Hom = Phase.FibreHom {U = Site.edgeAB} v v

  walk : T → Stream → Nat → Hom
  walk q x zero = Phase.phase-equality-hom refl q
  walk q x (suc n) =
    Phase.composeHom {U = Site.edgeAB}
      (Phase.phase-equality-hom refl (x n)) (walk q x n)

  walkPhase : ∀ q x n → Phase.phaseOf {U = Site.edgeAB} (walk q x n) ≡ charge q x n
  walkPhase q x zero = refl
  walkPhase q x (suc n) =
    trans (cong (F.triAdd (x n)) (walkPhase q x n))
          (F.triAdd-comm (x n) (charge q x n))

  restrictedWalkPhase : ∀ q x n →
    Phase.phaseOf {U = Site.vertexA} (Phase.restrictHom Site.aToAB (walk q x n))
    ≡ charge q x n
  restrictedWalkPhase q x n =
    trans (Phase.restrictHomPreservesPhase Site.aToAB (walk q x n))
          (walkPhase q x n)

-- Actual ordered paths of the existing generic group holonomy owner.
-- The path is on the depth ray, not a closed gauge loop.
phaseGroup : Group.Group T
phaseGroup = record
  { identity = F.triZero
  ; multiply = F.triAdd
  ; inverse = F.triNeg
  ; multiplyAssociative = λ a b c → sym (F.triAdd-assoc a b c)
  ; identityLeft = F.triAdd-identityˡ
  ; identityRight = F.triAdd-identityʳ
  ; inverseLeft = F.triAdd-inverseˡ
  ; inverseRight = F.triAdd-inverseʳ
  }

data DepthEdge : Nat → Nat → Set where
  advance : (n : Nat) → DepthEdge n (suc n)

advanceBy : Nat → Nat → Nat
advanceBy n zero = n
advanceBy n (suc k) = advanceBy (suc n) k

depthPath : (n k : Nat) → Gauge.Path DepthEdge n (advanceBy n k)
depthPath n zero = Gauge.empty
depthPath n (suc k) = Gauge._▷_ (advance n) (depthPath (suc n) k)

link : Stream → Gauge.GaugeField {Vertex = Nat} {G = T} DepthEdge
link x .n .(suc n) (advance n) = x n

transport : Stream → Nat → Nat → T
transport x n k = Gauge.holonomy phaseGroup (link x) (depthPath n k)

endpointTransport : ∀ q x n k →
  charge q x (advanceBy n k) ≡ F.triAdd (charge q x n) (transport x n k)
endpointTransport q x n zero = sym (F.triAdd-identityʳ (charge q x n))
endpointTransport q x n (suc k) =
  trans (endpointTransport q x (suc n) k)
        (sym (F.triAdd-assoc (charge q x n) (x n) (transport x (suc n) k)))

-- This is the original exact gauge telescope specialized to the depth ray.
endpointCovariance : ∀ gamma x n k →
  Gauge.holonomy phaseGroup (Gauge.gaugeAction phaseGroup gamma (link x)) (depthPath n k)
  ≡ F.triAdd (F.triAdd (gamma n) (transport x n k))
             (F.triNeg (gamma (advanceBy n k)))
endpointCovariance gamma x n k =
  Gauge.holonomyGaugeCovariant phaseGroup gamma (link x) (depthPath n k)

-- The original Eisenstein character takes additive charge to wave product.
waveStep : ∀ q x n →
  Wave.phase (charge q x (suc n))
  ≡ E.multiply (Wave.phase (charge q x n)) (Wave.phase (x n))
waveStep q x n = sym (Wave.phaseAdd (charge q x n) (x n))

-- All phases read back the increments and the initial anchor. A single
-- terminal phase does not: (1,2) and (0,0) both end at zero.
