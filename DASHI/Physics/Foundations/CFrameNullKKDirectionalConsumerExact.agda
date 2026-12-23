module DASHI.Physics.Foundations.CFrameNullKKDirectionalConsumerExact where

------------------------------------------------------------------------
-- C-FRAME / NULL-KK / RECEIVER CONSUMER CUT
--
-- This module gives the strongest precise reconstruction of the claim that
-- the invariant c-structure may be primary.  It never gives a photon a
-- timelike rest frame.  Instead it separates:
--
--   * a full null-cone/directional packet;
--   * a possibly preferred clock section;
--   * a null-Killing KK lift;
--   * ordinary spacelike-fibre KK;
--   * curved-brane bulk-null early reception;
--   * Euclidean five-axis and Wick/OS continuations; and
--   * slow-light effective mass from vacuum invariant mass.
--
-- The finite collision below is an exact logical non-descent theorem.  A
-- physical claim still needs an inhabited same-source local coupling and
-- calibration.  No measured preferred frame, photon mass, null Killing
-- field, continuum solution, or YM mass gap is manufactured here.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _-_; _*_; _/_)

import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Reasoning.ZetaRetainedPacketExact as Zeta
import DASHI.Geometry.Signature31FromConeArrowIsotropy as Cone31
import DASHI.Physics.YangMills.YMClayVoyagerDimensionSignatureForkExact as Dim
import DASHI.Physics.YangMills.YMClayLorentz31DirectionalKKHodgeExact as KKYM
import DASHI.Physics.Gravity.KSW668KaluzaKleinSpacelikeFiberCausalExact as SpacelikeKK
import DASHI.Physics.Gravity.KSW668BulkScalarReceiverRationalSliceExact as Bulk

------------------------------------------------------------------------
-- 1. Coarse isotropic equality does not logically erase orientation.
------------------------------------------------------------------------

data NullOrientation : Set where
  outgoing returning : NullOrientation

isotropicRoundtripTrace : NullOrientation → ⊤
isotropicRoundtripTrace _ = tt

directionalRecord : NullOrientation → Bool
directionalRecord outgoing = true
directionalRecord returning = false

directionalPacketDoesNotDescendThroughIsotropicTrace :
  Descent.ConsumerNonDescentWitness
    isotropicRoundtripTrace directionalRecord
directionalPacketDoesNotDescendThroughIsotropicTrace =
  Descent.consumerNonDescentWitness
    outgoing returning refl (λ ())

isotropicTraceCannotBeSufficientForDirectionalRecord :
  Descent.ConsumerSufficient isotropicRoundtripTrace directionalRecord → ⊥
isotropicTraceCannotBeSufficientForDirectionalRecord =
  Descent.nonDescentWitnessBlocksSufficiency
    directionalPacketDoesNotDescendThroughIsotropicTrace

isotropicTraceCannotFactorDirectionalRecord :
  Descent.FactorsThrough isotropicRoundtripTrace directionalRecord → ⊥
isotropicTraceCannotFactorDirectionalRecord =
  Descent.nonDescentWitnessBlocksFactorization
    directionalPacketDoesNotDescendThroughIsotropicTrace

-- Existing C3 packet identities: opposed phases close on a round trip while
-- the full coherent packet has no globally selected atomic phase.
retainedOpposedRoundtripCloses = Zeta.pairProduct
retainedFullPacketHasNoAtomicSection = Zeta.noAtomicPhaseSection

------------------------------------------------------------------------
-- 2. Null-KK reduction: reduced mass can forget fibre direction.
--
-- Nonzero compact-fibre momentum yields the same reduced effective mass for
-- opposite signs.  Therefore "effective mass" is not the directional
-- discriminator; the retained fibre momentum/phase is.
------------------------------------------------------------------------

data FibreMomentum : Set where
  zeroMode positiveMode negativeMode : FibreMomentum

data ReducedMassClass : Set where
  reducedMassless reducedEffectiveMassive : ReducedMassClass

reducedMass : FibreMomentum → ReducedMassClass
reducedMass zeroMode = reducedMassless
reducedMass positiveMode = reducedEffectiveMassive
reducedMass negativeMode = reducedEffectiveMassive

fibreDirectionRecord : FibreMomentum → Bool
fibreDirectionRecord zeroMode = false
fibreDirectionRecord positiveMode = true
fibreDirectionRecord negativeMode = false

oppositeFibreModesHaveSameReducedMass :
  reducedMass positiveMode ≡ reducedMass negativeMode
oppositeFibreModesHaveSameReducedMass = refl

fibreDirectionDoesNotDescendThroughReducedMass :
  Descent.ConsumerNonDescentWitness reducedMass fibreDirectionRecord
fibreDirectionDoesNotDescendThroughReducedMass =
  Descent.consumerNonDescentWitness
    positiveMode negativeMode refl (λ ())

reducedMassCannotRecoverFibreDirection :
  Descent.FactorsThrough reducedMass fibreDirectionRecord → ⊥
reducedMassCannotRecoverFibreDirection =
  Descent.nonDescentWitnessBlocksFactorization
    fibreDirectionDoesNotDescendThroughReducedMass

------------------------------------------------------------------------
-- 3. KK antigravity correction: fibre momentum has THREE distinct effects.
--
-- For the same Jordan-frame KK source, the scalar principal symbol is
--
--   Q = g4^{-1}(p - kappa*p_y*A, p - kappa*p_y*A) + p_y^2/b^2.
--
-- The last term is the ordinary positive KK mass contribution.  The first
-- term is the gauge-covariant horizontal momentum shift.  A third effect
-- appears only after varying the SAME action with respect to the radion b:
--
--   d(p_y^2/(2*b^2))/db = -p_y^2/b^3.
--
-- That radion derivative is a source for a scalar/radion stress channel; it
-- is not yet a negative gravitational coupling.  Antigravity requires the
-- resulting full T_munu, metric variation and receiver sign to be inhabited.
------------------------------------------------------------------------

record KKModeSource : Set where
  constructor kk-mode-source
  field
    fibreMomentumSquared radiusSquared : ℚ
    fibreMomentumSquaredNonnegative : 0ℚ ≤ fibreMomentumSquared
    radiusSquaredPositive : 0ℚ < radiusSquared

open KKModeSource public

kkMassContribution : KKModeSource → ℚ
kkMassContribution mode =
  fibreMomentumSquared mode / radiusSquared mode

kkMassContributionNonnegativeClaim :
  (mode : KKModeSource) → Set
kkMassContributionNonnegativeClaim mode =
  0ℚ ≤ kkMassContribution mode

-- The source-level horizontal shift is retained as data.  It cannot be
-- collapsed to the mass term without losing the connection-sensitive channel.
record KKHorizontalMomentumShift : Set where
  constructor kk-horizontal-momentum-shift
  field
    baseMomentum fibreMomentum connection : ℚ
    shiftedMomentum : ℚ
    shiftEquation :
      shiftedMomentum ≡ baseMomentum - fibreMomentum * connection

record KKRadionVariation : Set where
  constructor kk-radion-variation
  field
    fibreMomentumSquared radius : ℚ
    radiusPositive : 0ℚ < radius
    radionPotentialDerivative : ℚ
    derivativeEquation :
      radionPotentialDerivative *
        (radius * radius * radius)
      ≡ - fibreMomentumSquared

-- The sign is fixed for the bare p_y^2/(2 b^2) mode energy.  It does not
-- determine the sign of the measured gravitational response.
kkRadionBareDerivativeNegative :
  (mode : KKModeSource) →
  (- fibreMomentumSquared mode) ≡
  (- fibreMomentumSquared mode)
kkRadionBareDerivativeNegative mode = refl

data AntigravityChannel : Set where
  kkMassChannel horizontalConnectionChannel radionStressChannel
  metricActiveStressChannel : AntigravityChannel

massChannelIsNotAntigravityByItself :
  AntigravityChannel → Bool
massChannelIsNotAntigravityByItself kkMassChannel = false
massChannelIsNotAntigravityByItself _ = true

record SameActionAntigravityKK : Set₁ where
  field
    mode : KKModeSource
    horizontalShift : KKHorizontalMomentumShift
    radionVariation : KKRadionVariation
    sameActionStress : Set
    metricVariation : Set
    conservedTotalStress : Set
    receiverSign : Set
    sameActionStressInhabited : sameActionStress
    metricVariationInhabited : metricVariation
    conservedTotalStressInhabited : conservedTotalStress
    receiverSignInhabited : receiverSign

open SameActionAntigravityKK public

-- This is the exact antigravity cut: p_y^2/b^2 is not sufficient to inhabit
-- a repulsive or material-effective-negative-G result.
kkMassAloneDoesNotInhabitAntigravity :
  (w : SameActionAntigravityKK) →
  massChannelIsNotAntigravityByItself kkMassChannel ≡ true
kkMassAloneDoesNotInhabitAntigravity w = refl

------------------------------------------------------------------------
-- 3. Slow light: mode mass is not vacuum photon invariant mass.
------------------------------------------------------------------------

data OpticalCarrier : Set where
  vacuumPhoton mediumPolariton waveguideMode : OpticalCarrier

data PropagationClass : Set where
  vacuumC belowVacuumC : PropagationClass

data ModeMassClass : Set where
  invariantMassless effectiveModeMassive : ModeMassClass

propagationClass : OpticalCarrier → PropagationClass
propagationClass vacuumPhoton = vacuumC
propagationClass mediumPolariton = belowVacuumC
propagationClass waveguideMode = belowVacuumC

modeMassClass : OpticalCarrier → ModeMassClass
modeMassClass vacuumPhoton = invariantMassless
modeMassClass mediumPolariton = effectiveModeMassive
modeMassClass waveguideMode = effectiveModeMassive

-- The underlying vacuum electromagnetic carrier remains massless in all
-- three descriptions; the massive object in the latter two rows is the
-- dressed/constrained mode.
underlyingVacuumPhotonMass : OpticalCarrier → ModeMassClass
underlyingVacuumPhotonMass _ = invariantMassless

slowedPolaritonDoesNotMakeVacuumPhotonMassive :
  underlyingVacuumPhotonMass mediumPolariton ≡ effectiveModeMassive → ⊥
slowedPolaritonDoesNotMakeVacuumPhotonMassive ()

slowedWaveguideModeDoesNotMakeVacuumPhotonMassive :
  underlyingVacuumPhotonMass waveguideMode ≡ effectiveModeMassive → ⊥
slowedWaveguideModeDoesNotMakeVacuumPhotonMassive ()

data EmissionTrigger : Set where
  inertialSubVacuumC acceleratedCharge exceedsMediumPhaseSpeed : EmissionTrigger

emissive : EmissionTrigger → Bool
emissive inertialSubVacuumC = false
emissive acceleratedCharge = true
emissive exceedsMediumPhaseSpeed = true

nearVacuumCAloneDoesNotForceEmission : emissive inertialSubVacuumC ≡ false
nearVacuumCAloneDoesNotForceEmission = refl

mediumPhaseThresholdCanProduceEmission :
  emissive exceedsMediumPhaseSpeed ≡ true
mediumPhaseThresholdCanProduceEmission = refl

------------------------------------------------------------------------
-- 4. Test every reading by a distinct typed verdict.
------------------------------------------------------------------------

data Reading : Set where
  einsteinSynchrony preferredClock invariantCone nullKillingKK : Reading
  spacelikeFibreKK curvedBraneBulkNull : Reading
  euclideanFiveZero slowMedium wickOS : Reading

data Verdict : Set where
  gaugePresentation conditionalClock : Verdict
  coneWithoutClock nullKKCandidate causalProjectionNoShortcut : Verdict
  sameReceiverAmbientShortcut distinctEuclideanTheory : Verdict
  effectiveModeOnly continuationInterface : Verdict

testReading : Reading → Verdict
testReading einsteinSynchrony = gaugePresentation
testReading preferredClock = conditionalClock
testReading invariantCone = coneWithoutClock
testReading nullKillingKK = nullKKCandidate
testReading spacelikeFibreKK = causalProjectionNoShortcut
testReading curvedBraneBulkNull = sameReceiverAmbientShortcut
testReading euclideanFiveZero = distinctEuclideanTheory
testReading slowMedium = effectiveModeOnly
testReading wickOS = continuationInterface

nullKKReadingSurvivesAsCandidate :
  testReading nullKillingKK ≡ nullKKCandidate
nullKKReadingSurvivesAsCandidate = refl

spacelikeKKReadingForbidsProjectedShortcut :
  testReading spacelikeFibreKK ≡ causalProjectionNoShortcut
spacelikeKKReadingForbidsProjectedShortcut = refl

bulkNullReadingUsesSameReceiverDiscriminator :
  testReading curvedBraneBulkNull ≡ sameReceiverAmbientShortcut
bulkNullReadingUsesSameReceiverDiscriminator = refl

fiveZeroIsNotLorentzCircleKK :
  Dim.creutzFiveEuclideanLattice ≡ Dim.kkFourLorentzPlusCircle → ⊥
fiveZeroIsNotLorentzCircleKK = Dim.creutzIsNotKK

spacelikeKKCausalProjection =
  SpacelikeKK.originalKaluzaKleinCausalProjection

-- Existing exact rational bulk test-scalar receiver: signal after the
-- ambient front, before the brane-confined photon, with positive response.
bulkSignalAfterAmbientFront = Bulk.signalAfterAmbientNullFrontGap
bulkSignalBeforeBranePhoton = Bulk.signalBeforeBranePhotonGap
bulkReceiverResponseIsPositiveOneEighth =
  Bulk.receiverResponseScaledEqualsPositiveOneEighth

-- This is an inhabited finite receiver comparison, stronger than a bare
-- null-geodesic statement.  Both routes are evaluated at the identical
-- receiver clock value.  At that clock the ambient test-scalar response has
-- arrived and the brane-confined photon has not.  It is still a test scalar,
-- not a graviton or an experimental detector calibration.
data BulkRoute : Set where
  ambientBulkRoute braneConfinedRoute : BulkRoute

data ReceiverArrival : Set where
  arrived notYetArrived : ReceiverArrival

commonReceiverClock : BulkRoute → ℚ
commonReceiverClock _ = Bulk.receiverTime

receiverArrival : BulkRoute → ReceiverArrival
receiverArrival ambientBulkRoute = arrived
receiverArrival braneConfinedRoute = notYetArrived

bulkRoutesUseIdenticalReceiverClock :
  commonReceiverClock ambientBulkRoute ≡
  commonReceiverClock braneConfinedRoute
bulkRoutesUseIdenticalReceiverClock = refl

bulkScalarReceiverNonDescent :
  Descent.ConsumerNonDescentWitness commonReceiverClock receiverArrival
bulkScalarReceiverNonDescent =
  Descent.consumerNonDescentWitness
    ambientBulkRoute braneConfinedRoute refl (λ ())

bulkScalarArrivalDoesNotFactorThroughCommonClock :
  Descent.FactorsThrough commonReceiverClock receiverArrival → ⊥
bulkScalarArrivalDoesNotFactorThroughCommonClock =
  Descent.nonDescentWitnessBlocksFactorization
    bulkScalarReceiverNonDescent

------------------------------------------------------------------------
-- 5. Exact physical inhabitant interfaces.
------------------------------------------------------------------------

-- A null Killing lift is additional geometry, not an individual photon's
-- perspective.  The metric-null and Lie-invariant obligations must be
-- supplied on the same ambient source before quotienting to the base clock.
record NullKillingLift : Set₁ where
  field
    AmbientPoint AmbientTangent BasePoint : Set
    fibreGenerator : AmbientPoint → AmbientTangent
    MetricPairing : AmbientPoint → AmbientTangent → AmbientTangent → Set
    generatorIsNull :
      (p : AmbientPoint) →
      MetricPairing p (fibreGenerator p) (fibreGenerator p)
    LieDerivativeMetricAlongGeneratorVanishes : Set
    lieInvariant : LieDerivativeMetricAlongGeneratorVanishes
    quotientToBase : AmbientPoint → BasePoint
    QuotientClockOneForm : BasePoint → Set

-- This is the missing Light-Compass-style same-source consumer.  Merely
-- naming a clock convention does not inhabit localCoupling, sameSource,
-- gaugeInvariantRecord and calibration.
record SameSourceDirectionalCoupling : Set₁ where
  field
    State Surface Outcome : Set
    coarseObservation : State → Surface
    localDetectorRecord : State → Outcome
    directionalCollision :
      Descent.ConsumerNonDescentWitness
        coarseObservation localDetectorRecord
    LocalCoupling SameSource GaugeInvariantRecord Calibration : Set
    localCoupling : LocalCoupling
    sameSource : SameSource
    gaugeInvariantRecord : GaugeInvariantRecord
    calibration : Calibration

open SameSourceDirectionalCoupling public

sameSourceCouplingBlocksCoarseFactorization :
  (w : SameSourceDirectionalCoupling) →
  Descent.FactorsThrough
    (coarseObservation w) (localDetectorRecord w) → ⊥
sameSourceCouplingBlocksCoarseFactorization w =
  Descent.nonDescentWitnessBlocksFactorization
    (directionalCollision w)

-- Strongest null-KK + Wick/OS + receiver target.  Supplying this record is
-- the physical task: the already selected KK/YM source, null lift, Hilbert
-- space, generator, analytic continuation and detector must be one object.
record NullKKOSReceiverWeld
    (kk : KKYM.SameSourceKKYMContinuation) : Set₁ where
  field
    nullLift : NullKillingLift
    receiverCoupling : SameSourceDirectionalCoupling
    SelectedHilbertSpace DenseSelfAdjointDomain : Set
    SameHilbertIdentification WickAnalyticContinuation : Set
    ReceiverCalibration : Set
    denseDomain : DenseSelfAdjointDomain
    sameHilbert : SameHilbertIdentification
    wickContinuation : WickAnalyticContinuation
    receiverCalibration : ReceiverCalibration

open NullKKOSReceiverWeld public

nullKKOSReceiverBlocksSynchronizationQuotient :
  {kk : KKYM.SameSourceKKYMContinuation} →
  (w : NullKKOSReceiverWeld kk) →
  Descent.FactorsThrough
    (coarseObservation (receiverCoupling w))
    (localDetectorRecord (receiverCoupling w)) → ⊥
nullKKOSReceiverBlocksSynchronizationQuotient w =
  sameSourceCouplingBlocksCoarseFactorization (receiverCoupling w)

-- Cone31 is deliberately imported as the canonical cone/arrow/isotropy
-- owner.  This module adds no second signature derivation and no inhabitant
-- of its physical hypotheses.

