module DASHI.Reasoning.QEFGCPEDConnectedTransportExact where

-- Johl Brown / DASHI: original nine-site alternating braid, 369 addresses,
-- antipodal-five, dependent residual and phase-history programme.
-- James Michael DuPont: QEF_GCPED five stages (13 Dec 2026).
-- JD Redding: converse triangle proposal. New selected equal-tick weld:
-- 5-stage and 12-step clocks, actual donor sites, shared orientation.
-- Classical CRT, Artin braid and finite group transport retain attribution.
-- No protocol admission, field-product equality or new topological proof.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Relation.Nullary using (yes; no)
import DASHI.Reasoning.QEFGCPEDProceduralRelayExact as R
import DASHI.Reasoning.QEFGCPEDAntipodalFiveWeldExact as A
import DASHI.Foundations.C3NineSiteAlternatingOrbitExact as B
import DASHI.Foundations.C3NineSiteBalancedChartExact as Chart
import DASHI.Foundations.C3NineSiteSixStepMirrorExact as Mirror
import DASHI.Foundations.C3BraidFramingInformationLossExact as Framing
import DASHI.Algebra.BalancedTernary as BT
import DASHI.Algebra.Trit as T
import DASHI.Foundations.BalancedTernaryAntipodalResidualCodecExact as O
import DASHI.Foundations.Base369FiveModePhaseQuotientExact as P
import DASHI.Foundations.RecursiveRadixHypervoxel as V
import DASHI.Moonshine.Monster3BFiniteHeisenbergGeneratorsExact as G
import DASHI.Reasoning.TypedHyperfabricCore as H
import DASHI.Mathematics.CrossPollination.PolySignBoundaryPhaseHistoryExact as History
import DASHI.Foundations.Base369TriTruthField as F
import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as Antipode
import DASHI.Algebra.TriadicDepthOneCharacters as C3
import DASHI.Moonshine.C3FourierConjugationExact as Fourier
import DASHI.Moonshine.Monster3BPhaseTransportExact as MonsterPhase
import DASHI.Foundations.BalancedTernaryPointedDepthRefinementExact as Depth
import Data.Vec as Vec
import DASHI.Analysis.ZetaIrrationalFibreCommutingSquareBidiExact as Square
import DASHI.Biology.SignedSSPFRACTRANWeaveExact as Signed
import DASHI.Reasoning.TrialecticThreeCellHyperformSynthesisExact as Cell
import DASHI.Reasoning.TrialecticGrothendieckThreeCellDescentExact as Groth
import DASHI.Reasoning.TrialecticThreeCellCarryDepthExact as Carry
import DASHI.Reasoning.TrialecticBoundaryFaceNonfactorabilityExact as Face
import DASHI.Reasoning.TrialecticGrothendieckTransportCoherenceExact as Coh
import DASHI.Reasoning.RelationalBranchCobordismGeometry as Pants
import DASHI.Reasoning.TypedHyperfabricPantsGluingBridgeExact as Seam
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Fabric
import DASHI.Foundations.Base369FaceSheetPunctureIncidenceIdentityExact as CubeFace
import DASHI.Foundations.Base369Ternary27HypervoxelStratificationExact as Strata
import Data.Sum.Base as Sum
import DASHI.Unified.HyperfabricPunctured27Projective13OrientationExact as CubeProjective
import Base369 as Base
import DASHI.Foundations.StageAtlasZeroToEleven as Atlas12
import DASHI.Foundations.StageValuationBundleAtlas as Guard
import DASHI.Foundations.P13UnitGroupC12Witness as P13
import DASHI.Interop.PrimeLaneStage12ActionAdapter as Adapter
import DASHI.Foundations.Base369MobiusTransport as Mobius
import DASHI.Biology.HalfChartNineRingQuotientExact as Half
import DASHI.Moonshine.Monster196884FibreInterferenceExact as MonsterFibre
import DASHI.Moonshine.Base369ZetaHeisenbergFiftyFourCarrierExact as Zeta54
import DASHI.Wikimedia.ShemZeta54ZeroGluingExact as Shem53
import DASHI.Programmes.FRACDASHNumericInterpreterTargetExact as FRACTRAN


------------------------------------------------------------------------
-- The role-labelled donor configuration, not an invented orbit.
------------------------------------------------------------------------
readRole : R.Role → B.Triple B.Site → B.Site
readRole R.sign = B.first
readRole R.object = B.second
readRole R.interpretant = B.third

roleAfterRotation : ∀ r x →
  readRole r (B.rotate x) ≡ readRole (R.nextRole r) x
roleAfterRotation R.sign (B.triple a b c) = refl
roleAfterRotation R.object (B.triple a b c) = refl
roleAfterRotation R.interpretant (B.triple a b c) = refl

roleShift : ∀ t r →
  readRole r (B.configuration (B.shift4 t)) ≡
  readRole (R.nextRole r) (B.configuration t)
roleShift t r = trans (cong (readRole r) (B.rotateConfiguration t))
  (roleAfterRotation r (B.configuration t))

-- An actual inverse on the selected 12 configurations. Arbitrary triples
-- are not silently assigned a phase. This recovers phase, NOT winding.
readPhase : B.Triple B.Site → Maybe B.T12
readPhase (B.triple B.TL B.BR B.MM) = just B.t0
readPhase (B.triple B.TM B.MR B.BM) = just B.t1
readPhase (B.triple B.MM B.TR B.BL) = just B.t2
readPhase (B.triple B.BM B.TM B.ML) = just B.t3
readPhase (B.triple B.BR B.MM B.TL) = just B.t4
readPhase (B.triple B.MR B.BM B.TM) = just B.t5
readPhase (B.triple B.TR B.BL B.MM) = just B.t6
readPhase (B.triple B.TM B.ML B.BM) = just B.t7
readPhase (B.triple B.MM B.TL B.BR) = just B.t8
readPhase (B.triple B.BM B.TM B.MR) = just B.t9
readPhase (B.triple B.BL B.MM B.TR) = just B.t10
readPhase (B.triple B.ML B.BM B.TM) = just B.t11
readPhase _ = nothing

phaseReadback : ∀ t → readPhase (B.configuration t) ≡ just t
phaseReadback B.t0 = refl
phaseReadback B.t1 = refl
phaseReadback B.t2 = refl
phaseReadback B.t3 = refl
phaseReadback B.t4 = refl
phaseReadback B.t5 = refl
phaseReadback B.t6 = refl
phaseReadback B.t7 = refl
phaseReadback B.t8 = refl
phaseReadback B.t9 = refl
phaseReadback B.t10 = refl
phaseReadback B.t11 = refl

justInjective : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
justInjective refl = refl

labelledConfigurationInjective : ∀ {t u} →
  B.configuration t ≡ B.configuration u → t ≡ u
labelledConfigurationInjective {t} {u} eq = justInjective
  (trans (sym (phaseReadback t)) (trans (cong readPhase eq) (phaseReadback u)))

-- A selected four-class observer of the donor phase rotations.
-- It is not an unordered-set inverse on arbitrary input configurations.
data Shape : Set where
  shape0 shape1 shape2 shape3 : Shape

shape : B.T12 → Shape
shape B.t0 = shape0
shape B.t1 = shape1
shape B.t2 = shape2
shape B.t3 = shape3
shape B.t4 = shape0
shape B.t5 = shape1
shape B.t6 = shape2
shape B.t7 = shape3
shape B.t8 = shape0
shape B.t9 = shape1
shape B.t10 = shape2
shape B.t11 = shape3

shapeShift : ∀ t → shape (B.shift4 t) ≡ shape t
shapeShift B.t0 = refl
shapeShift B.t1 = refl
shapeShift B.t2 = refl
shapeShift B.t3 = refl
shapeShift B.t4 = refl
shapeShift B.t5 = refl
shapeShift B.t6 = refl
shapeShift B.t7 = refl
shapeShift B.t8 = refl
shapeShift B.t9 = refl
shapeShift B.t10 = refl
shapeShift B.t11 = refl

shapeLosesRoleMark : shape B.t0 ≡ shape B.t4
shapeLosesRoleMark = refl

roleMarkDiffers : B.configuration B.t0 ≡ B.configuration B.t4 → ⊥
roleMarkDiffers ()

------------------------------------------------------------------------
-- Coordinate weld: existing nine-site chart -> six original field
-- coordinates -> original rank-three / depth-two address. Rows of the
-- three labelled sites form the first block; columns the second.
------------------------------------------------------------------------
toTrit : BT.Trit → T.Trit
toTrit BT.neg = T.neg
toTrit BT.zero = T.zer
toTrit BT.pos = T.pos

fromTrit : T.Trit → BT.Trit
fromTrit T.neg = BT.neg
fromTrit T.zer = BT.zero
fromTrit T.pos = BT.pos

sitePair : B.Site → T.Trit × T.Trit
sitePair s = toTrit (Chart.row (Chart.encode s)) , toTrit (Chart.column (Chart.encode s))

pairSite : T.Trit × T.Trit → B.Site
pairSite (a , b) = Chart.decode (Chart.point (fromTrit a) (fromTrit b))

siteRoundTrip : ∀ s → pairSite (proj₁ (sitePair s) , proj₂ (sitePair s)) ≡ s
siteRoundTrip B.TL = refl
siteRoundTrip B.TM = refl
siteRoundTrip B.TR = refl
siteRoundTrip B.ML = refl
siteRoundTrip B.MM = refl
siteRoundTrip B.MR = refl
siteRoundTrip B.BL = refl
siteRoundTrip B.BM = refl
siteRoundTrip B.BR = refl

pairRoundTrip : ∀ p → sitePair (pairSite p) ≡ p
pairRoundTrip (T.neg , T.neg) = refl
pairRoundTrip (T.neg , T.zer) = refl
pairRoundTrip (T.neg , T.pos) = refl
pairRoundTrip (T.zer , T.neg) = refl
pairRoundTrip (T.zer , T.zer) = refl
pairRoundTrip (T.zer , T.pos) = refl
pairRoundTrip (T.pos , T.neg) = refl
pairRoundTrip (T.pos , T.zer) = refl
pairRoundTrip (T.pos , T.pos) = refl

pack : B.Triple B.Site → G.X6
pack (B.triple a b c) = G.x6
  (proj₁ (sitePair a)) (proj₁ (sitePair b)) (proj₁ (sitePair c))
  (proj₂ (sitePair a)) (proj₂ (sitePair b)) (proj₂ (sitePair c))

unpack : G.X6 → B.Triple B.Site
unpack (G.x6 a b c d e f) =
  B.triple (pairSite (a , d)) (pairSite (b , e)) (pairSite (c , f))

unpackPack : ∀ x → unpack (pack x) ≡ x
unpackPack (B.triple a b c)
  rewrite siteRoundTrip a | siteRoundTrip b | siteRoundTrip c = refl

packUnpack : ∀ x → pack (unpack x) ≡ x
packUnpack (G.x6 a b c d e f)
  rewrite pairRoundTrip (a , d) | pairRoundTrip (b , e) | pairRoundTrip (c , f) = refl

axis : T.Trit → V.Axis3
axis T.neg = V.axis-low
axis T.zer = V.axis-mid
axis T.pos = V.axis-high

unaxis : V.Axis3 → T.Trit
unaxis V.axis-low = T.neg
unaxis V.axis-mid = T.zer
unaxis V.axis-high = T.pos

unaxisAxis : ∀ a → unaxis (axis a) ≡ a
unaxisAxis T.neg = refl
unaxisAxis T.zer = refl
unaxisAxis T.pos = refl

axisUnaxis : ∀ a → axis (unaxis a) ≡ a
axisUnaxis V.axis-low = refl
axisUnaxis V.axis-mid = refl
axisUnaxis V.axis-high = refl

block : T.Trit → T.Trit → T.Trit → V.AxisBlock 3
block a b c = V.block-cons (axis a) (V.block-cons (axis b) (V.block-cons (axis c) V.block-root))

address : G.X6 → V.TernaryAddress 3 2
address (G.x6 a b c d e f) =
  V.address-refine (V.address-refine V.address-root (block a b c)) (block d e f)

fromAddress : V.TernaryAddress 3 2 → G.X6
fromAddress (V.address-refine
  (V.address-refine V.address-root
    (V.block-cons a (V.block-cons b (V.block-cons c V.block-root))))
  (V.block-cons d (V.block-cons e (V.block-cons f V.block-root)))) =
  G.x6 (unaxis a) (unaxis b) (unaxis c) (unaxis d) (unaxis e) (unaxis f)

fromAddressAddress : ∀ x → fromAddress (address x) ≡ x
fromAddressAddress (G.x6 a b c d e f)
  rewrite unaxisAxis a | unaxisAxis b | unaxisAxis c |
          unaxisAxis d | unaxisAxis e | unaxisAxis f = refl

addressFromAddress : ∀ x → address (fromAddress x) ≡ x
addressFromAddress (V.address-refine
  (V.address-refine V.address-root
    (V.block-cons a (V.block-cons b (V.block-cons c V.block-root))))
  (V.block-cons d (V.block-cons e (V.block-cons f V.block-root))))
  rewrite axisUnaxis a | axisUnaxis b | axisUnaxis c |
          axisUnaxis d | axisUnaxis e | axisUnaxis f = refl

configurationAddress : B.T12 → V.TernaryAddress 3 2
configurationAddress t = address (pack (B.configuration t))

addressPhase : V.TernaryAddress 3 2 → Maybe B.T12
addressPhase x = readPhase (unpack (fromAddress x))

addressPhaseReadback : ∀ t → addressPhase (configurationAddress t) ≡ just t
addressPhaseReadback t
  rewrite fromAddressAddress (pack (B.configuration t)) |
          unpackPack (B.configuration t) = phaseReadback t

configurationCoarse : ∀ t → V.TernaryAddress 3 1
configurationCoarse t = V.coarsen (configurationAddress t)

configurationFine : ∀ t → V.AxisBlock 3
configurationFine t = V.fineBlock (configurationAddress t)

rejoinAddress : ∀ t →
  V.address-refine (configurationCoarse t) (configurationFine t) ≡ configurationAddress t
rejoinAddress t with configurationAddress t
... | V.address-refine p b = refl

-- All 729 coordinates admit the chart, but not all belong to this braid.
outsideSelectedOrbit : readPhase (B.triple B.MM B.MM B.MM) ≡ nothing
outsideSelectedOrbit = refl

------------------------------------------------------------------------
-- Product of the two original clocks. One tick each is a selected
-- scheduling convention, not permission to advance the actual relay.
------------------------------------------------------------------------
record Clock : Set where
  constructor clock
  field
    stage : R.Stage
    phase : B.T12

open Clock public

previous : B.T12 → B.T12
previous B.t0 = B.t11
previous B.t1 = B.t0
previous B.t2 = B.t1
previous B.t3 = B.t2
previous B.t4 = B.t3
previous B.t5 = B.t4
previous B.t6 = B.t5
previous B.t7 = B.t6
previous B.t8 = B.t7
previous B.t9 = B.t8
previous B.t10 = B.t9
previous B.t11 = B.t10

nextPrevious : ∀ t → B.next (previous t) ≡ t
nextPrevious B.t0 = refl
nextPrevious B.t1 = refl
nextPrevious B.t2 = refl
nextPrevious B.t3 = refl
nextPrevious B.t4 = refl
nextPrevious B.t5 = refl
nextPrevious B.t6 = refl
nextPrevious B.t7 = refl
nextPrevious B.t8 = refl
nextPrevious B.t9 = refl
nextPrevious B.t10 = refl
nextPrevious B.t11 = refl

previousNext : ∀ t → previous (B.next t) ≡ t
previousNext B.t0 = refl
previousNext B.t1 = refl
previousNext B.t2 = refl
previousNext B.t3 = refl
previousNext B.t4 = refl
previousNext B.t5 = refl
previousNext B.t6 = refl
previousNext B.t7 = refl
previousNext B.t8 = refl
previousNext B.t9 = refl
previousNext B.t10 = refl
previousNext B.t11 = refl

tick : Clock → Clock
tick (clock s t) = clock (A.advance s) (B.next t)

untick : Clock → Clock
untick (clock s t) = clock (A.retreat s) (previous t)

untickTick : ∀ x → untick (tick x) ≡ x
untickTick (clock s t) = cong₂ clock (A.retreatAdvance s) (previousNext t)

tickUntick : ∀ x → tick (untick x) ≡ x
tickUntick (clock s t) = cong₂ clock (A.advanceRetreat s) (nextPrevious t)

iterate : ∀ {X : Set} → (X → X) → Nat → X → X
iterate f zero x = x
iterate f (suc n) x = f (iterate f n x)

initial : Clock
initial = clock R.invitation B.t0

atTick : Nat → Clock
atTick n = iterate tick n initial

-- CRT inverse table generated from the original stage and phase order.
-- Exact right inverse over ALL pairs, rather than a cardinality argument.
tickIndex : Clock → Nat
tickIndex (clock R.invitation B.t0) = 0
tickIndex (clock R.invitation B.t1) = 25
tickIndex (clock R.invitation B.t2) = 50
tickIndex (clock R.invitation B.t3) = 15
tickIndex (clock R.invitation B.t4) = 40
tickIndex (clock R.invitation B.t5) = 5
tickIndex (clock R.invitation B.t6) = 30
tickIndex (clock R.invitation B.t7) = 55
tickIndex (clock R.invitation B.t8) = 20
tickIndex (clock R.invitation B.t9) = 45
tickIndex (clock R.invitation B.t10) = 10
tickIndex (clock R.invitation B.t11) = 35
tickIndex (clock R.psalmody B.t0) = 36
tickIndex (clock R.psalmody B.t1) = 1
tickIndex (clock R.psalmody B.t2) = 26
tickIndex (clock R.psalmody B.t3) = 51
tickIndex (clock R.psalmody B.t4) = 16
tickIndex (clock R.psalmody B.t5) = 41
tickIndex (clock R.psalmody B.t6) = 6
tickIndex (clock R.psalmody B.t7) = 31
tickIndex (clock R.psalmody B.t8) = 56
tickIndex (clock R.psalmody B.t9) = 21
tickIndex (clock R.psalmody B.t10) = 46
tickIndex (clock R.psalmody B.t11) = 11
tickIndex (clock R.reading B.t0) = 12
tickIndex (clock R.reading B.t1) = 37
tickIndex (clock R.reading B.t2) = 2
tickIndex (clock R.reading B.t3) = 27
tickIndex (clock R.reading B.t4) = 52
tickIndex (clock R.reading B.t5) = 17
tickIndex (clock R.reading B.t6) = 42
tickIndex (clock R.reading B.t7) = 7
tickIndex (clock R.reading B.t8) = 32
tickIndex (clock R.reading B.t9) = 57
tickIndex (clock R.reading B.t10) = 22
tickIndex (clock R.reading B.t11) = 47
tickIndex (clock R.canticle B.t0) = 48
tickIndex (clock R.canticle B.t1) = 13
tickIndex (clock R.canticle B.t2) = 38
tickIndex (clock R.canticle B.t3) = 3
tickIndex (clock R.canticle B.t4) = 28
tickIndex (clock R.canticle B.t5) = 53
tickIndex (clock R.canticle B.t6) = 18
tickIndex (clock R.canticle B.t7) = 43
tickIndex (clock R.canticle B.t8) = 8
tickIndex (clock R.canticle B.t9) = 33
tickIndex (clock R.canticle B.t10) = 58
tickIndex (clock R.canticle B.t11) = 23
tickIndex (clock R.dismissal B.t0) = 24
tickIndex (clock R.dismissal B.t1) = 49
tickIndex (clock R.dismissal B.t2) = 14
tickIndex (clock R.dismissal B.t3) = 39
tickIndex (clock R.dismissal B.t4) = 4
tickIndex (clock R.dismissal B.t5) = 29
tickIndex (clock R.dismissal B.t6) = 54
tickIndex (clock R.dismissal B.t7) = 19
tickIndex (clock R.dismissal B.t8) = 44
tickIndex (clock R.dismissal B.t9) = 9
tickIndex (clock R.dismissal B.t10) = 34
tickIndex (clock R.dismissal B.t11) = 59

clockReadback : ∀ x → atTick (tickIndex x) ≡ x
clockReadback (clock R.invitation B.t0) = refl
clockReadback (clock R.invitation B.t1) = refl
clockReadback (clock R.invitation B.t2) = refl
clockReadback (clock R.invitation B.t3) = refl
clockReadback (clock R.invitation B.t4) = refl
clockReadback (clock R.invitation B.t5) = refl
clockReadback (clock R.invitation B.t6) = refl
clockReadback (clock R.invitation B.t7) = refl
clockReadback (clock R.invitation B.t8) = refl
clockReadback (clock R.invitation B.t9) = refl
clockReadback (clock R.invitation B.t10) = refl
clockReadback (clock R.invitation B.t11) = refl
clockReadback (clock R.psalmody B.t0) = refl
clockReadback (clock R.psalmody B.t1) = refl
clockReadback (clock R.psalmody B.t2) = refl
clockReadback (clock R.psalmody B.t3) = refl
clockReadback (clock R.psalmody B.t4) = refl
clockReadback (clock R.psalmody B.t5) = refl
clockReadback (clock R.psalmody B.t6) = refl
clockReadback (clock R.psalmody B.t7) = refl
clockReadback (clock R.psalmody B.t8) = refl
clockReadback (clock R.psalmody B.t9) = refl
clockReadback (clock R.psalmody B.t10) = refl
clockReadback (clock R.psalmody B.t11) = refl
clockReadback (clock R.reading B.t0) = refl
clockReadback (clock R.reading B.t1) = refl
clockReadback (clock R.reading B.t2) = refl
clockReadback (clock R.reading B.t3) = refl
clockReadback (clock R.reading B.t4) = refl
clockReadback (clock R.reading B.t5) = refl
clockReadback (clock R.reading B.t6) = refl
clockReadback (clock R.reading B.t7) = refl
clockReadback (clock R.reading B.t8) = refl
clockReadback (clock R.reading B.t9) = refl
clockReadback (clock R.reading B.t10) = refl
clockReadback (clock R.reading B.t11) = refl
clockReadback (clock R.canticle B.t0) = refl
clockReadback (clock R.canticle B.t1) = refl
clockReadback (clock R.canticle B.t2) = refl
clockReadback (clock R.canticle B.t3) = refl
clockReadback (clock R.canticle B.t4) = refl
clockReadback (clock R.canticle B.t5) = refl
clockReadback (clock R.canticle B.t6) = refl
clockReadback (clock R.canticle B.t7) = refl
clockReadback (clock R.canticle B.t8) = refl
clockReadback (clock R.canticle B.t9) = refl
clockReadback (clock R.canticle B.t10) = refl
clockReadback (clock R.canticle B.t11) = refl
clockReadback (clock R.dismissal B.t0) = refl
clockReadback (clock R.dismissal B.t1) = refl
clockReadback (clock R.dismissal B.t2) = refl
clockReadback (clock R.dismissal B.t3) = refl
clockReadback (clock R.dismissal B.t4) = refl
clockReadback (clock R.dismissal B.t5) = refl
clockReadback (clock R.dismissal B.t6) = refl
clockReadback (clock R.dismissal B.t7) = refl
clockReadback (clock R.dismissal B.t8) = refl
clockReadback (clock R.dismissal B.t9) = refl
clockReadback (clock R.dismissal B.t10) = refl
clockReadback (clock R.dismissal B.t11) = refl

jointPeriod : ∀ x → iterate tick 60 x ≡ x
jointPeriod (clock R.invitation B.t0) = refl
jointPeriod (clock R.invitation B.t1) = refl
jointPeriod (clock R.invitation B.t2) = refl
jointPeriod (clock R.invitation B.t3) = refl
jointPeriod (clock R.invitation B.t4) = refl
jointPeriod (clock R.invitation B.t5) = refl
jointPeriod (clock R.invitation B.t6) = refl
jointPeriod (clock R.invitation B.t7) = refl
jointPeriod (clock R.invitation B.t8) = refl
jointPeriod (clock R.invitation B.t9) = refl
jointPeriod (clock R.invitation B.t10) = refl
jointPeriod (clock R.invitation B.t11) = refl
jointPeriod (clock R.psalmody B.t0) = refl
jointPeriod (clock R.psalmody B.t1) = refl
jointPeriod (clock R.psalmody B.t2) = refl
jointPeriod (clock R.psalmody B.t3) = refl
jointPeriod (clock R.psalmody B.t4) = refl
jointPeriod (clock R.psalmody B.t5) = refl
jointPeriod (clock R.psalmody B.t6) = refl
jointPeriod (clock R.psalmody B.t7) = refl
jointPeriod (clock R.psalmody B.t8) = refl
jointPeriod (clock R.psalmody B.t9) = refl
jointPeriod (clock R.psalmody B.t10) = refl
jointPeriod (clock R.psalmody B.t11) = refl
jointPeriod (clock R.reading B.t0) = refl
jointPeriod (clock R.reading B.t1) = refl
jointPeriod (clock R.reading B.t2) = refl
jointPeriod (clock R.reading B.t3) = refl
jointPeriod (clock R.reading B.t4) = refl
jointPeriod (clock R.reading B.t5) = refl
jointPeriod (clock R.reading B.t6) = refl
jointPeriod (clock R.reading B.t7) = refl
jointPeriod (clock R.reading B.t8) = refl
jointPeriod (clock R.reading B.t9) = refl
jointPeriod (clock R.reading B.t10) = refl
jointPeriod (clock R.reading B.t11) = refl
jointPeriod (clock R.canticle B.t0) = refl
jointPeriod (clock R.canticle B.t1) = refl
jointPeriod (clock R.canticle B.t2) = refl
jointPeriod (clock R.canticle B.t3) = refl
jointPeriod (clock R.canticle B.t4) = refl
jointPeriod (clock R.canticle B.t5) = refl
jointPeriod (clock R.canticle B.t6) = refl
jointPeriod (clock R.canticle B.t7) = refl
jointPeriod (clock R.canticle B.t8) = refl
jointPeriod (clock R.canticle B.t9) = refl
jointPeriod (clock R.canticle B.t10) = refl
jointPeriod (clock R.canticle B.t11) = refl
jointPeriod (clock R.dismissal B.t0) = refl
jointPeriod (clock R.dismissal B.t1) = refl
jointPeriod (clock R.dismissal B.t2) = refl
jointPeriod (clock R.dismissal B.t3) = refl
jointPeriod (clock R.dismissal B.t4) = refl
jointPeriod (clock R.dismissal B.t5) = refl
jointPeriod (clock R.dismissal B.t6) = refl
jointPeriod (clock R.dismissal B.t7) = refl
jointPeriod (clock R.dismissal B.t8) = refl
jointPeriod (clock R.dismissal B.t9) = refl
jointPeriod (clock R.dismissal B.t10) = refl
jointPeriod (clock R.dismissal B.t11) = refl

fiveTicks : stage (atTick 5) ≡ R.invitation
fiveTicks = refl

fiveTicksNotSameConfiguration :
  B.configuration (phase (atTick 5)) ≡ B.configuration (phase initial) → ⊥
fiveTicksNotSameConfiguration ()

twelveTicks : phase (atTick 12) ≡ B.t0
twelveTicks = refl

twelveTicksNotSameStage : stage (atTick 12) ≡ stage initial → ⊥
twelveTicksNotSameStage ()

-- No map from the stage clock can intertwine its successor with the
-- donor phase successor; five steps of the latter have no fixed point.
phaseFiveNotFixed : ∀ t → iterate B.next 5 t ≡ t → ⊥
phaseFiveNotFixed B.t0 ()
phaseFiveNotFixed B.t1 ()
phaseFiveNotFixed B.t2 ()
phaseFiveNotFixed B.t3 ()
phaseFiveNotFixed B.t4 ()
phaseFiveNotFixed B.t5 ()
phaseFiveNotFixed B.t6 ()
phaseFiveNotFixed B.t7 ()
phaseFiveNotFixed B.t8 ()
phaseFiveNotFixed B.t9 ()
phaseFiveNotFixed B.t10 ()
phaseFiveNotFixed B.t11 ()

iterateNaturality : ∀ {X Y : Set} (f : X → Y) (a : X → X) (b : Y → Y) →
  (∀ x → f (a x) ≡ b (f x)) → ∀ n x →
  f (iterate a n x) ≡ iterate b n (f x)
iterateNaturality f a b commute zero x = refl
iterateNaturality f a b commute (suc n) x =
  trans (commute (iterate a n x)) (cong b (iterateNaturality f a b commute n x))

noStagePhaseIntertwiner : (f : R.Stage → B.T12) →
  (∀ s → f (A.advance s) ≡ B.next (f s)) → ⊥
noStagePhaseIntertwiner f commute =
  phaseFiveNotFixed (f R.invitation)
    (sym (iterateNaturality f A.advance B.next commute 5 R.invitation))

------------------------------------------------------------------------
-- Shared orientation fibre: stage label and star vertex cannot carry
-- inconsistent signs. Retain phase separately; no spatial mirror is
-- silently equated with this orientation.
------------------------------------------------------------------------
toResidual : R.Orientation → O.Orientation2
toResidual R.forward = O.direct
toResidual R.converse = O.counter

fromResidual : O.Orientation2 → R.Orientation
fromResidual O.direct = R.forward
fromResidual O.counter = R.converse

orientationReadback : ∀ o → fromResidual (toResidual o) ≡ o
orientationReadback R.forward = refl
orientationReadback R.converse = refl

residualReadback : ∀ o → toResidual (fromResidual o) ≡ o
residualReadback O.direct = refl
residualReadback O.counter = refl

record Port : Set where
  constructor port
  field
    portClock : Clock
    vertex : R.Vertex

open Port public

stageCoordinate : Port → A.OrientedStage
stageCoordinate (port (clock s t) (R.vertex o r)) = s , toResidual o

pointedCoordinate : Port → P.PointedNonary10
pointedCoordinate p = A.encodePointed (stageCoordinate p)

restorePort : P.PointedNonary10 → B.T12 → R.Role → Port
restorePort p t r with A.decodePointed p
... | s , o = port (clock s t) (R.vertex (fromResidual o) r)

restorePortReadback : ∀ p →
  restorePort (pointedCoordinate p) (phase (portClock p)) (R.Vertex.role (vertex p)) ≡ p
restorePortReadback (port (clock s t) (R.vertex o r))
  rewrite A.decodeEncodePointed (s , toResidual o) | orientationReadback o = refl

advancePort : Port → Port
advancePort (port x v) = port (tick x) v

retreatPort : Port → Port
retreatPort (port x v) = port (untick x) v

portReadback : ∀ p → retreatPort (advancePort p) ≡ p
portReadback (port x v) = cong (λ y → port y v) (untickTick x)

portForwardReadback : ∀ p → advancePort (retreatPort p) ≡ p
portForwardReadback (port x v) = cong (λ y → port y v) (tickUntick x)

portPointedTransport : ∀ p →
  pointedCoordinate (advancePort p) ≡ A.pointedAdvance (pointedCoordinate p)
portPointedTransport (port (clock s t) (R.vertex o r)) =
  sym (A.pointedAdvanceIntertwines (s , toResidual o))

portSite : Port → B.Site
portSite p = readRole (R.Vertex.role (vertex p)) (B.configuration (phase (portClock p)))

flipPort : Port → Port
flipPort (port x v) = port x (R.opposite v)

flipPortTwice : ∀ p → flipPort (flipPort p) ≡ p
flipPortTwice (port x v) = cong (port x) (R.oppositeTwice v)

flipPortCommutes : ∀ p → flipPort (advancePort p) ≡ advancePort (flipPort p)
flipPortCommutes (port x v) = refl

-- The existing six-vertex incidence graph carries the actual donor
-- endpoint sites at each slice. Orientation is retained in the vertices,
-- not pretended to be a second independent physical strand.
edgeSites : Clock → R.Edge → B.Site × B.Site
edgeSites x e =
  portSite (port x (R.edgeStart e)) , portSite (port x (R.edgeEnd e))

slice : Clock → H.GlobalSection (R.incidentFabric (B.Site × B.Site))
slice x = R.sectionFromEdgeValues (edgeSites x)

sliceReadback : ∀ x e → H.edgeValue (slice x) e ≡ edgeSites x e
sliceReadback x e = refl

sliceCompatible : ∀ x {v e} (m : R.DiagramIncidence v e) →
  H.restrict (R.incidentFabric (B.Site × B.Site)) m (H.vertexValue (slice x) v)
  ≡ edgeSites x e
sliceCompatible x m = H.compatible (slice x) m

-- Actual history receiver: reuse phase history and ordered holonomy.
-- A unit phase per tick is an explicit example, not source semantics.
unitPhaseFive : History.charge F.triZero History.constantUnit 5 ≡ F.triNeg F.triOne
unitPhaseFive = refl

unitPhaseNotClosed : History.charge F.triZero History.constantUnit 5 ≡ F.triZero → ⊥
unitPhaseNotClosed ()

unitPhaseSixty : History.charge F.triZero History.constantUnit 60 ≡ F.triZero
unitPhaseSixty = refl

historyStepReadback : ∀ n →
  History.increments (History.charge F.triZero History.constantUnit) n ≡ F.triOne
historyStepReadback n = History.incrementsRoundTrip F.triZero History.constantUnit n

-- Neither phase nor a labelled endpoint reconstructs arbitrary framing;
-- use Framing.sameEndpoint / differentFraming, and original history
-- incrementsRoundTrip for path readback. No publication claim follows.

------------------------------------------------------------------------
-- The literal unordered occupancy quotient and its missing role mark.
------------------------------------------------------------------------

or : Bool → Bool → Bool
or true _ = true
or false b = b

occupied : B.Triple B.Site → B.Site → Bool
occupied (B.triple a b c) s = or (B.siteEq s a) (or (B.siteEq s b) (B.siteEq s c))

occupancy : B.T12 → B.Site → Bool
occupancy t = occupied (B.configuration t)

occupancyByShape : Shape → B.Site → Bool
occupancyByShape shape0 = occupancy B.t0
occupancyByShape shape1 = occupancy B.t1
occupancyByShape shape2 = occupancy B.t2
occupancyByShape shape3 = occupancy B.t3

occupancyFactors : ∀ t s → occupancy t s ≡ occupancyByShape (shape t) s
occupancyFactors B.t0 B.TL = refl
occupancyFactors B.t0 B.TM = refl
occupancyFactors B.t0 B.TR = refl
occupancyFactors B.t0 B.ML = refl
occupancyFactors B.t0 B.MM = refl
occupancyFactors B.t0 B.MR = refl
occupancyFactors B.t0 B.BL = refl
occupancyFactors B.t0 B.BM = refl
occupancyFactors B.t0 B.BR = refl
occupancyFactors B.t1 B.TL = refl
occupancyFactors B.t1 B.TM = refl
occupancyFactors B.t1 B.TR = refl
occupancyFactors B.t1 B.ML = refl
occupancyFactors B.t1 B.MM = refl
occupancyFactors B.t1 B.MR = refl
occupancyFactors B.t1 B.BL = refl
occupancyFactors B.t1 B.BM = refl
occupancyFactors B.t1 B.BR = refl
occupancyFactors B.t2 B.TL = refl
occupancyFactors B.t2 B.TM = refl
occupancyFactors B.t2 B.TR = refl
occupancyFactors B.t2 B.ML = refl
occupancyFactors B.t2 B.MM = refl
occupancyFactors B.t2 B.MR = refl
occupancyFactors B.t2 B.BL = refl
occupancyFactors B.t2 B.BM = refl
occupancyFactors B.t2 B.BR = refl
occupancyFactors B.t3 B.TL = refl
occupancyFactors B.t3 B.TM = refl
occupancyFactors B.t3 B.TR = refl
occupancyFactors B.t3 B.ML = refl
occupancyFactors B.t3 B.MM = refl
occupancyFactors B.t3 B.MR = refl
occupancyFactors B.t3 B.BL = refl
occupancyFactors B.t3 B.BM = refl
occupancyFactors B.t3 B.BR = refl
occupancyFactors B.t4 B.TL = refl
occupancyFactors B.t4 B.TM = refl
occupancyFactors B.t4 B.TR = refl
occupancyFactors B.t4 B.ML = refl
occupancyFactors B.t4 B.MM = refl
occupancyFactors B.t4 B.MR = refl
occupancyFactors B.t4 B.BL = refl
occupancyFactors B.t4 B.BM = refl
occupancyFactors B.t4 B.BR = refl
occupancyFactors B.t5 B.TL = refl
occupancyFactors B.t5 B.TM = refl
occupancyFactors B.t5 B.TR = refl
occupancyFactors B.t5 B.ML = refl
occupancyFactors B.t5 B.MM = refl
occupancyFactors B.t5 B.MR = refl
occupancyFactors B.t5 B.BL = refl
occupancyFactors B.t5 B.BM = refl
occupancyFactors B.t5 B.BR = refl
occupancyFactors B.t6 B.TL = refl
occupancyFactors B.t6 B.TM = refl
occupancyFactors B.t6 B.TR = refl
occupancyFactors B.t6 B.ML = refl
occupancyFactors B.t6 B.MM = refl
occupancyFactors B.t6 B.MR = refl
occupancyFactors B.t6 B.BL = refl
occupancyFactors B.t6 B.BM = refl
occupancyFactors B.t6 B.BR = refl
occupancyFactors B.t7 B.TL = refl
occupancyFactors B.t7 B.TM = refl
occupancyFactors B.t7 B.TR = refl
occupancyFactors B.t7 B.ML = refl
occupancyFactors B.t7 B.MM = refl
occupancyFactors B.t7 B.MR = refl
occupancyFactors B.t7 B.BL = refl
occupancyFactors B.t7 B.BM = refl
occupancyFactors B.t7 B.BR = refl
occupancyFactors B.t8 B.TL = refl
occupancyFactors B.t8 B.TM = refl
occupancyFactors B.t8 B.TR = refl
occupancyFactors B.t8 B.ML = refl
occupancyFactors B.t8 B.MM = refl
occupancyFactors B.t8 B.MR = refl
occupancyFactors B.t8 B.BL = refl
occupancyFactors B.t8 B.BM = refl
occupancyFactors B.t8 B.BR = refl
occupancyFactors B.t9 B.TL = refl
occupancyFactors B.t9 B.TM = refl
occupancyFactors B.t9 B.TR = refl
occupancyFactors B.t9 B.ML = refl
occupancyFactors B.t9 B.MM = refl
occupancyFactors B.t9 B.MR = refl
occupancyFactors B.t9 B.BL = refl
occupancyFactors B.t9 B.BM = refl
occupancyFactors B.t9 B.BR = refl
occupancyFactors B.t10 B.TL = refl
occupancyFactors B.t10 B.TM = refl
occupancyFactors B.t10 B.TR = refl
occupancyFactors B.t10 B.ML = refl
occupancyFactors B.t10 B.MM = refl
occupancyFactors B.t10 B.MR = refl
occupancyFactors B.t10 B.BL = refl
occupancyFactors B.t10 B.BM = refl
occupancyFactors B.t10 B.BR = refl
occupancyFactors B.t11 B.TL = refl
occupancyFactors B.t11 B.TM = refl
occupancyFactors B.t11 B.TR = refl
occupancyFactors B.t11 B.ML = refl
occupancyFactors B.t11 B.MM = refl
occupancyFactors B.t11 B.MR = refl
occupancyFactors B.t11 B.BL = refl
occupancyFactors B.t11 B.BM = refl
occupancyFactors B.t11 B.BR = refl

signature : B.T12 → Bool × (Bool × Bool)
signature t = occupancy t B.TL , (occupancy t B.TR , occupancy t B.MR)

decodeShape : Bool × (Bool × Bool) → Shape
decodeShape (true , _) = shape0
decodeShape (false , (true , _)) = shape2
decodeShape (false , (false , true)) = shape1
decodeShape (false , (false , false)) = shape3

shapeSignatureReadback : ∀ t → decodeShape (signature t) ≡ shape t
shapeSignatureReadback B.t0 = refl
shapeSignatureReadback B.t1 = refl
shapeSignatureReadback B.t2 = refl
shapeSignatureReadback B.t3 = refl
shapeSignatureReadback B.t4 = refl
shapeSignatureReadback B.t5 = refl
shapeSignatureReadback B.t6 = refl
shapeSignatureReadback B.t7 = refl
shapeSignatureReadback B.t8 = refl
shapeSignatureReadback B.t9 = refl
shapeSignatureReadback B.t10 = refl
shapeSignatureReadback B.t11 = refl

sameOccupancySameShape : ∀ {t u} →
  (∀ s → occupancy t s ≡ occupancy u s) → shape t ≡ shape u
sameOccupancySameShape {t} {u} eq =
  trans (sym (shapeSignatureReadback t))
    (trans (cong decodeShape
      (cong₂ _,_ (eq B.TL) (cong₂ _,_ (eq B.TR) (eq B.MR))))
      (shapeSignatureReadback u))

sameShapeSameOccupancy : ∀ {t u} → shape t ≡ shape u →
  ∀ s → occupancy t s ≡ occupancy u s
sameShapeSameOccupancy {t} {u} eq s =
  trans (occupancyFactors t s)
    (trans (cong (λ q → occupancyByShape q s) eq)
      (sym (occupancyFactors u s)))

roleMark : B.T12 → R.Role
roleMark B.t0 = R.sign
roleMark B.t1 = R.sign
roleMark B.t2 = R.sign
roleMark B.t3 = R.sign
roleMark B.t4 = R.object
roleMark B.t5 = R.object
roleMark B.t6 = R.object
roleMark B.t7 = R.object
roleMark B.t8 = R.interpretant
roleMark B.t9 = R.interpretant
roleMark B.t10 = R.interpretant
roleMark B.t11 = R.interpretant

restorePhase : Shape → R.Role → B.T12
restorePhase shape0 R.sign = B.t0
restorePhase shape0 R.object = B.t4
restorePhase shape0 R.interpretant = B.t8
restorePhase shape1 R.sign = B.t1
restorePhase shape1 R.object = B.t5
restorePhase shape1 R.interpretant = B.t9
restorePhase shape2 R.sign = B.t2
restorePhase shape2 R.object = B.t6
restorePhase shape2 R.interpretant = B.t10
restorePhase shape3 R.sign = B.t3
restorePhase shape3 R.object = B.t7
restorePhase shape3 R.interpretant = B.t11

markedPhaseReadback : ∀ t → restorePhase (shape t) (roleMark t) ≡ t
markedPhaseReadback B.t0 = refl
markedPhaseReadback B.t1 = refl
markedPhaseReadback B.t2 = refl
markedPhaseReadback B.t3 = refl
markedPhaseReadback B.t4 = refl
markedPhaseReadback B.t5 = refl
markedPhaseReadback B.t6 = refl
markedPhaseReadback B.t7 = refl
markedPhaseReadback B.t8 = refl
markedPhaseReadback B.t9 = refl
markedPhaseReadback B.t10 = refl
markedPhaseReadback B.t11 = refl

shapeRestore : ∀ q r → shape (restorePhase q r) ≡ q
shapeRestore shape0 R.sign = refl
shapeRestore shape0 R.object = refl
shapeRestore shape0 R.interpretant = refl
shapeRestore shape1 R.sign = refl
shapeRestore shape1 R.object = refl
shapeRestore shape1 R.interpretant = refl
shapeRestore shape2 R.sign = refl
shapeRestore shape2 R.object = refl
shapeRestore shape2 R.interpretant = refl
shapeRestore shape3 R.sign = refl
shapeRestore shape3 R.object = refl
shapeRestore shape3 R.interpretant = refl

roleRestore : ∀ q r → roleMark (restorePhase q r) ≡ r
roleRestore shape0 R.sign = refl
roleRestore shape0 R.object = refl
roleRestore shape0 R.interpretant = refl
roleRestore shape1 R.sign = refl
roleRestore shape1 R.object = refl
roleRestore shape1 R.interpretant = refl
roleRestore shape2 R.sign = refl
roleRestore shape2 R.object = refl
roleRestore shape2 R.interpretant = refl
roleRestore shape3 R.sign = refl
roleRestore shape3 R.object = refl
roleRestore shape3 R.interpretant = refl

markShift : ∀ t → roleMark (B.shift4 t) ≡ R.nextRole (roleMark t)
markShift B.t0 = refl
markShift B.t1 = refl
markShift B.t2 = refl
markShift B.t3 = refl
markShift B.t4 = refl
markShift B.t5 = refl
markShift B.t6 = refl
markShift B.t7 = refl
markShift B.t8 = refl
markShift B.t9 = refl
markShift B.t10 = refl
markShift B.t11 = refl

------------------------------------------------------------------------
-- First joint return, with a bound proof rather than a sample of 60 ticks.
------------------------------------------------------------------------
-- Use the standard natural-number bound, not a second bounded carrier.
strictSelf : ∀ {n} → n < n → ⊥
strictSelf {zero} ()
strictSelf {suc n} (s≤s p) = strictSelf p

nextIndex : Nat → Nat
nextIndex n with n ≟ 59
... | yes _ = zero
... | no _ = suc n

nextIndexNotLast : ∀ n → (n ≡ 59 → ⊥) → nextIndex n ≡ suc n
nextIndexNotLast n neq with n ≟ 59
... | yes eq = ⊥-elim (neq eq)
... | no _ = refl

tickIndexStep : ∀ x → tickIndex (tick x) ≡ nextIndex (tickIndex x)
tickIndexStep (clock R.invitation B.t0) = refl
tickIndexStep (clock R.invitation B.t1) = refl
tickIndexStep (clock R.invitation B.t2) = refl
tickIndexStep (clock R.invitation B.t3) = refl
tickIndexStep (clock R.invitation B.t4) = refl
tickIndexStep (clock R.invitation B.t5) = refl
tickIndexStep (clock R.invitation B.t6) = refl
tickIndexStep (clock R.invitation B.t7) = refl
tickIndexStep (clock R.invitation B.t8) = refl
tickIndexStep (clock R.invitation B.t9) = refl
tickIndexStep (clock R.invitation B.t10) = refl
tickIndexStep (clock R.invitation B.t11) = refl
tickIndexStep (clock R.psalmody B.t0) = refl
tickIndexStep (clock R.psalmody B.t1) = refl
tickIndexStep (clock R.psalmody B.t2) = refl
tickIndexStep (clock R.psalmody B.t3) = refl
tickIndexStep (clock R.psalmody B.t4) = refl
tickIndexStep (clock R.psalmody B.t5) = refl
tickIndexStep (clock R.psalmody B.t6) = refl
tickIndexStep (clock R.psalmody B.t7) = refl
tickIndexStep (clock R.psalmody B.t8) = refl
tickIndexStep (clock R.psalmody B.t9) = refl
tickIndexStep (clock R.psalmody B.t10) = refl
tickIndexStep (clock R.psalmody B.t11) = refl
tickIndexStep (clock R.reading B.t0) = refl
tickIndexStep (clock R.reading B.t1) = refl
tickIndexStep (clock R.reading B.t2) = refl
tickIndexStep (clock R.reading B.t3) = refl
tickIndexStep (clock R.reading B.t4) = refl
tickIndexStep (clock R.reading B.t5) = refl
tickIndexStep (clock R.reading B.t6) = refl
tickIndexStep (clock R.reading B.t7) = refl
tickIndexStep (clock R.reading B.t8) = refl
tickIndexStep (clock R.reading B.t9) = refl
tickIndexStep (clock R.reading B.t10) = refl
tickIndexStep (clock R.reading B.t11) = refl
tickIndexStep (clock R.canticle B.t0) = refl
tickIndexStep (clock R.canticle B.t1) = refl
tickIndexStep (clock R.canticle B.t2) = refl
tickIndexStep (clock R.canticle B.t3) = refl
tickIndexStep (clock R.canticle B.t4) = refl
tickIndexStep (clock R.canticle B.t5) = refl
tickIndexStep (clock R.canticle B.t6) = refl
tickIndexStep (clock R.canticle B.t7) = refl
tickIndexStep (clock R.canticle B.t8) = refl
tickIndexStep (clock R.canticle B.t9) = refl
tickIndexStep (clock R.canticle B.t10) = refl
tickIndexStep (clock R.canticle B.t11) = refl
tickIndexStep (clock R.dismissal B.t0) = refl
tickIndexStep (clock R.dismissal B.t1) = refl
tickIndexStep (clock R.dismissal B.t2) = refl
tickIndexStep (clock R.dismissal B.t3) = refl
tickIndexStep (clock R.dismissal B.t4) = refl
tickIndexStep (clock R.dismissal B.t5) = refl
tickIndexStep (clock R.dismissal B.t6) = refl
tickIndexStep (clock R.dismissal B.t7) = refl
tickIndexStep (clock R.dismissal B.t8) = refl
tickIndexStep (clock R.dismissal B.t9) = refl
tickIndexStep (clock R.dismissal B.t10) = refl
tickIndexStep (clock R.dismissal B.t11) = refl

indexAtBound : ∀ n → n < 60 → tickIndex (atTick n) ≡ n
indexAtBound zero _ = refl
indexAtBound (suc n) (s≤s p) =
  trans (tickIndexStep (atTick n))
    (trans (cong nextIndex (indexAtBound n (≤-step p)))
      (nextIndexNotLast n (λ eq → strictSelf (subst (λ k → k < 59) eq p))))

firstJointReturn : ∀ n → n < 60 → atTick n ≡ initial → n ≡ zero
firstJointReturn n p eq = trans (sym (indexAtBound n p)) (cong tickIndex eq)

-- Explicit typed boundary counterexample to using orientation as framing.
sameBareEndpointNotSameFraming : Framing.untwisted ≡ Framing.oneFullTurn → ⊥
sameBareEndpointNotSameFraming = Framing.differentFraming

framingCollision : Framing.forgetFraming Framing.untwisted ≡
  Framing.forgetFraming Framing.oneFullTurn
framingCollision = Framing.sameEndpoint

------------------------------------------------------------------------
-- Actual local star data: retain one local site and the opposite endpoint
-- for each incident edge. Ordered restriction depends on incidence.
-- This does not require unequal role sites to be equal.
------------------------------------------------------------------------

record LocalFrame (v : R.Vertex) : Set where
  field
    localSite : B.Site
    adjacentSite : (e : R.Edge) → R.DiagramIncidence v e → B.Site

open LocalFrame public

restrictLocal : ∀ {v e} → R.DiagramIncidence v e → LocalFrame v → B.Site × B.Site
restrictLocal (R.atStart e) row = localSite row , adjacentSite row e (R.atStart e)
restrictLocal (R.atEnd e) row = adjacentSite row e (R.atEnd e) , localSite row

localFabric : H.TypedHyperfabric R.Vertex R.Edge
localFabric = R.diagramFabric LocalFrame (λ _ → B.Site × B.Site) restrictLocal

neighborAt : ∀ x {v e} → R.DiagramIncidence v e → B.Site
neighborAt x (R.atStart e) = portSite (port x (R.edgeEnd e))
neighborAt x (R.atEnd e) = portSite (port x (R.edgeStart e))

localFrameAt : ∀ x v → LocalFrame v
localFrameAt x v = record
  { localSite = portSite (port x v)
  ; adjacentSite = λ e m → neighborAt x m }

localRestrictionsAgree : ∀ x {v e} (m : R.DiagramIncidence v e) →
  restrictLocal m (localFrameAt x v) ≡ edgeSites x e
localRestrictionsAgree x (R.atStart e) = refl
localRestrictionsAgree x (R.atEnd e) = refl

localSection : Clock → H.GlobalSection localFabric
localSection x = record
  { vertexValue = localFrameAt x
  ; edgeValue = edgeSites x
  ; compatible = localRestrictionsAgree x
  ; sectionReceipt = "Ordered endpoint pairs agree at both ends; local sites are not identified." }

readStar : H.GlobalSection localFabric → B.Triple B.Site
readStar s = B.triple
  (localSite (H.vertexValue s (R.vertex R.forward R.sign)))
  (localSite (H.vertexValue s (R.vertex R.forward R.object)))
  (localSite (H.vertexValue s (R.vertex R.forward R.interpretant)))

starReadsConfiguration : ∀ x → readStar (localSection x) ≡ B.configuration (phase x)
starReadsConfiguration x with B.configuration (phase x)
... | B.triple a b c = refl

starReadsPhase : ∀ x → readPhase (readStar (localSection x)) ≡ just (phase x)
starReadsPhase x = trans (cong readPhase (starReadsConfiguration x)) (phaseReadback (phase x))

-- Consecutive role edges move real data; orientation pairing is at the
-- same site and is not a second physical strand.
converseEdgeSameSite : ∀ x r →
  edgeSites x (R.conversePair r) ≡
  (readRole r (B.configuration (phase x)) , readRole r (B.configuration (phase x)))
converseEdgeSameSite x r = refl

signObjectEdgeChanges :
  edgeSites initial (R.triangleEdge R.forward R.sign) ≡
  edgeSites (atTick 5) (R.triangleEdge R.forward R.sign) → ⊥
signObjectEdgeChanges ()

-- A naive identity restriction on raw sites would wrongly identify
-- distinct role positions. It cannot represent the original slice.
identitySiteFabric : H.TypedHyperfabric R.Vertex R.Edge
identitySiteFabric = R.diagramFabric (λ _ → B.Site) (λ _ → B.Site) (λ _ s → s)

noIdentitySiteSection : (s : H.GlobalSection identitySiteFabric) →
  H.vertexValue s (R.vertex R.forward R.sign) ≡ B.TL →
  H.vertexValue s (R.vertex R.forward R.object) ≡ B.BR → ⊥
noIdentitySiteSection s signAt objectAt = differentSites
  (trans (sym signAt)
    (trans (H.compatible s (R.atStart (R.triangleEdge R.forward R.sign)))
      (trans (sym (H.compatible s (R.atEnd (R.triangleEdge R.forward R.sign))))
        objectAt)))
  where
    differentSites : B.TL ≡ B.BR → ⊥
    differentSites ()

-- Recover the selected complete port from the actual star section plus
-- the pointed stage coordinate and role. No independently asserted phase.
restoreFromStar : P.PointedNonary10 → H.GlobalSection localFabric →
  R.Role → Maybe Port
restoreFromStar p s r with readPhase (readStar s)
... | nothing = nothing
... | just t = just (restorePort p t r)

restoreFromStarReadback : ∀ p →
  restoreFromStar (pointedCoordinate p) (localSection (portClock p))
    (R.Vertex.role (vertex p)) ≡ just p
restoreFromStarReadback p
  rewrite starReadsPhase (portClock p) =
  cong just (restorePortReadback p)

restoreFromAddress : P.PointedNonary10 → V.TernaryAddress 3 2 → R.Role → Maybe Port
restoreFromAddress p a r with addressPhase a
... | nothing = nothing
... | just t = just (restorePort p t r)

restoreFromAddressReadback : ∀ p →
  restoreFromAddress (pointedCoordinate p) (configurationAddress (phase (portClock p)))
    (R.Vertex.role (vertex p)) ≡ just p
restoreFromAddressReadback p
  rewrite addressPhaseReadback (phase (portClock p)) =
  cong just (restorePortReadback p)

------------------------------------------------------------------------
-- Operational weld, not a second synchronized clock.
-- Redding Plate XIX, PR 1 b36d3f30 (converse hypothesis, not its proof);
-- DuPont five stages; Johl Brown original signed FRACDASH and trialectic
-- owners. Selected finite computation below is DASHI synthesis only.
------------------------------------------------------------------------

-- Use the SAME labelled orbit to form the original T^3 participant cells.
-- The third coordinate is a retained zero in this selected planar instance.
toSSP : BT.Trit → SSP.SSPTrit
toSSP BT.neg = SSP.sspNegOne
toSSP BT.zero = SSP.sspZero
toSSP BT.pos = SSP.sspPosOne

fromSSP : SSP.SSPTrit → BT.Trit
fromSSP SSP.sspNegOne = BT.neg
fromSSP SSP.sspZero = BT.zero
fromSSP SSP.sspPosOne = BT.pos

siteCell : B.Site → Cell.TrialecticBasis3Cell
siteCell s = Fabric.ternary27Point
  (toSSP (Chart.row (Chart.encode s)))
  (toSSP (Chart.column (Chart.encode s))) SSP.sspZero

cellSite : Cell.TrialecticBasis3Cell → B.Site
cellSite c = Chart.decode (Chart.point (fromSSP (Fabric.x c)) (fromSSP (Fabric.y c)))

cellSiteReadback : ∀ s → cellSite (siteCell s) ≡ s
cellSiteReadback B.TL = refl
cellSiteReadback B.TM = refl
cellSiteReadback B.TR = refl
cellSiteReadback B.ML = refl
cellSiteReadback B.MM = refl
cellSiteReadback B.MR = refl
cellSiteReadback B.BL = refl
cellSiteReadback B.BM = refl
cellSiteReadback B.BR = refl

-- Psalmody supplies a selected cyclic synthesis choice, with the third
-- participant retained as the synthesis cell. It is NOT inferred from
-- the two endpoints alone. This is the existing rotateCell construction.
spokenBoundary : B.Triple B.Site → Cell.CompatibleThreeCellTrialecticBoundary
spokenBoundary (B.triple s o i) =
  Cell.coordinatesToCompatibleBoundary
    (Cell.structured-boundary-coordinates
      (siteCell s) (siteCell o) (siteCell i)
      (siteCell i) (siteCell s) (siteCell o))

spokenRotationAB : ∀ x →
  Coh.rotateCell (Cell.edgeAB (spokenBoundary x)) ≡ Cell.edgeBC (spokenBoundary x)
spokenRotationAB (B.triple s o i) = refl

spokenRotationBC : ∀ x →
  Coh.rotateCell (Cell.edgeBC (spokenBoundary x)) ≡ Cell.edgeCA (spokenBoundary x)
spokenRotationBC (B.triple s o i) = refl

spokenRotationCA : ∀ x →
  Coh.rotateCell (Cell.edgeCA (spokenBoundary x)) ≡ Cell.edgeAB (spokenBoundary x)
spokenRotationCA (B.triple s o i) = refl

-- Reading actually glues the three local cells using the original sheaf.
readBoundary : Cell.CompatibleThreeCellTrialecticBoundary →
  Cell.CompatibleThreeCellTrialecticBoundary
readBoundary b = Groth.glueStructured (Groth.structuredLocals b) (Groth.structuredCompatibility b)

readBoundaryExact : ∀ b → readBoundary b ≡ b
readBoundaryExact = Groth.structuredGlueRoundTrip

recoverSpoken : Cell.CompatibleThreeCellTrialecticBoundary → B.Triple B.Site
recoverSpoken b = B.triple
  (cellSite (Cell.leftCell (Cell.edgeAB b)))
  (cellSite (Cell.rightCell (Cell.edgeAB b)))
  (cellSite (Cell.rightCell (Cell.edgeBC b)))

spokenReadback : ∀ x → recoverSpoken (spokenBoundary x) ≡ x
spokenReadback (B.triple s o i)
  rewrite cellSiteReadback s | cellSiteReadback o | cellSiteReadback i = refl

readingReadback : ∀ x → recoverSpoken (readBoundary (spokenBoundary x)) ≡ x
readingReadback x =
  trans (cong recoverSpoken (readBoundaryExact (spokenBoundary x))) (spokenReadback x)

-- Face label is supplied independently. The selected output is a finite
-- additive coordinate receiver (row/column sums mod 3, face tag in z).
-- This is a concrete example of mediation, not a theory of ethical truth.
sspToField : SSP.SSPTrit → Base.TriTruth
sspToField SSP.sspNegOne = Base.tri-high
sspToField SSP.sspZero = Base.tri-low
sspToField SSP.sspPosOne = Base.tri-mid

fieldToSSP : Base.TriTruth → SSP.SSPTrit
fieldToSSP Base.tri-high = SSP.sspNegOne
fieldToSSP Base.tri-low = SSP.sspZero
fieldToSSP Base.tri-mid = SSP.sspPosOne

sumThree : SSP.SSPTrit → SSP.SSPTrit → SSP.SSPTrit → SSP.SSPTrit
sumThree a b c = fieldToSSP (F.triAdd (F.triAdd (sspToField a) (sspToField b)) (sspToField c))

faceTag : Face.TriadicFaceRelation → SSP.SSPTrit
faceTag Face.reciprocalFace = SSP.sspPosOne
faceTag Face.underdeterminedFace = SSP.sspZero
faceTag Face.coerciveFace = SSP.sspNegOne

selectedMediation : Cell.CompatibleThreeCellTrialecticBoundary →
  Face.TriadicFaceRelation → Cell.TrialecticBasis3Cell
selectedMediation b f =
  let a = Cell.leftCell (Cell.edgeAB b)
      c = Cell.rightCell (Cell.edgeAB b)
      d = Cell.rightCell (Cell.edgeBC b)
  in Fabric.ternary27Point
    (sumThree (Fabric.x a) (Fabric.x c) (Fabric.x d))
    (sumThree (Fabric.y a) (Fabric.y c) (Fabric.y d))
    (faceTag f)

selectedFaceLaw : Groth.FaceMediationLaw
selectedFaceLaw b f output = output ≡ selectedMediation b f

canticleSection : (b : Cell.CompatibleThreeCellTrialecticBoundary) →
  Face.TriadicFaceRelation → Groth.GrothendieckFaceMediatedSection selectedFaceLaw
canticleSection b f = record
  { Groth.localSections = Groth.structuredLocals b
  ; Groth.localCompatibility = Groth.structuredCompatibility b
  ; Groth.face = f
  ; Groth.nextDepthCell = selectedMediation (readBoundary b) f
  ; Groth.faceMediation = refl }

-- Dismissal is a real donor carry that preserves the entire lower source.
dismissalCarry : (d : Nat) (b : Cell.CompatibleThreeCellTrialecticBoundary)
  (f : Face.TriadicFaceRelation) →
  Carry.TrialecticCellCarryStep d
    (Groth.mediatedStructuredState (canticleSection b f))
    (Groth.toSecondOrderCellGluing (canticleSection b f))
dismissalCarry d b f = Carry.promoteGrothendieckMediated d (canticleSection b f)

carryReopensBraid : ∀ d t f →
  recoverSpoken (Cell.structuredBoundary
    (Carry.retainedSource (dismissalCarry d (spokenBoundary (B.configuration t)) f)))
    ≡ B.configuration t
carryReopensBraid d t f = readingReadback (B.configuration t)

carryDepthAdvances : ∀ d b f → Carry.promotedDepth (dismissalCarry d b f) ≡ suc d
carryDepthAdvances d b f = refl

carryRetainsFaceTag : ∀ d b f →
  Fabric.z (Carry.nextDepthCell (dismissalCarry d b f)) ≡ faceTag f
carryRetainsFaceTag d b f = refl

-- Same compatible boundary really can produce different promoted cells.
faceChoiceChangesCarry : ∀ d b →
  Carry.nextDepthCell (dismissalCarry d b Face.reciprocalFace) ≡
  Carry.nextDepthCell (dismissalCarry d b Face.underdeterminedFace) → ⊥
faceChoiceChangesCarry d b eq = distinctTags (cong Fabric.z eq)
  where
  distinctTags : SSP.sspPosOne ≡ SSP.sspZero → ⊥
  distinctTags ()

-- Reuse actual finite pants substitution, NOT just a picture of a split.
-- The ordered output ports label the three relational strands; the
-- canonical capacity/amplitude fixture is a separate channel observable.
roleChannel : R.Role → Pants.BranchChannel
roleChannel R.sign = Pants.fineChannelA
roleChannel R.object = Pants.fineChannelB
roleChannel R.interpretant = Pants.remainderChannel1

pantsExposeRoles : Pants.fineOutputs Pants.composedOneToThree ≡
  roleChannel R.sign ∷ roleChannel R.object ∷ roleChannel R.interpretant ∷ []
pantsExposeRoles = refl

pantsSeam : Pants.InterfaceMatch Pants.selectedChannel2 Pants.innerInputChannel2
pantsSeam = Pants.outerInnerMatch

pantsConservation : Pants.CapacityConservative Pants.composedOneToThree
pantsConservation = Pants.composedCapacityConservative

pantsWaveConservation : Pants.WaveConservative Pants.composedOneToThree
pantsWaveConservation = Pants.composedWaveConservative

------------------------------------------------------------------------
-- Signed executable IR: each inner directed edge gives the actual signed
-- row/column displacement. Offset +1 realizes bounded signed coordinates
-- as nonnegative prime exponents (0,1,2); it is not a general Z^n codec.
------------------------------------------------------------------------

tritExponent : BT.Trit → Nat
tritExponent BT.neg = 0
tritExponent BT.zero = 1
tritExponent BT.pos = 2

signedDifference : BT.Trit → BT.Trit → Signed.SignedMultiplicity
signedDifference BT.neg BT.neg = Signed.zeroMultiplicity
signedDifference BT.neg BT.zero = Signed.positiveMultiplicity 1
signedDifference BT.neg BT.pos = Signed.positiveMultiplicity 2
signedDifference BT.zero BT.neg = Signed.negativeMultiplicity 1
signedDifference BT.zero BT.zero = Signed.zeroMultiplicity
signedDifference BT.zero BT.pos = Signed.positiveMultiplicity 1
signedDifference BT.pos BT.neg = Signed.negativeMultiplicity 2
signedDifference BT.pos BT.zero = Signed.negativeMultiplicity 1
signedDifference BT.pos BT.pos = Signed.zeroMultiplicity

numeratorExponent : Signed.SignedMultiplicity → Nat
numeratorExponent (Signed.positiveMultiplicity n) = n
numeratorExponent _ = 0

denominatorExponent : Signed.SignedMultiplicity → Nat
denominatorExponent (Signed.negativeMultiplicity n) = n
denominatorExponent _ = 0

differenceReverses : ∀ a b →
  signedDifference b a ≡ Signed.negateMultiplicity (signedDifference a b)
differenceReverses BT.neg BT.neg = refl
differenceReverses BT.neg BT.zero = refl
differenceReverses BT.neg BT.pos = refl
differenceReverses BT.zero BT.neg = refl
differenceReverses BT.zero BT.zero = refl
differenceReverses BT.zero BT.pos = refl
differenceReverses BT.pos BT.neg = refl
differenceReverses BT.pos BT.zero = refl
differenceReverses BT.pos BT.pos = refl

differenceBalance : ∀ a b →
  tritExponent b + denominatorExponent (signedDifference a b) ≡
  tritExponent a + numeratorExponent (signedDifference a b)
differenceBalance BT.neg BT.neg = refl
differenceBalance BT.neg BT.zero = refl
differenceBalance BT.neg BT.pos = refl
differenceBalance BT.zero BT.neg = refl
differenceBalance BT.zero BT.zero = refl
differenceBalance BT.zero BT.pos = refl
differenceBalance BT.pos BT.neg = refl
differenceBalance BT.pos BT.zero = refl
differenceBalance BT.pos BT.pos = refl

differenceEnabled : ∀ a b →
  denominatorExponent (signedDifference a b) ≤ tritExponent a
differenceEnabled BT.neg BT.neg = z≤n
differenceEnabled BT.neg BT.zero = z≤n
differenceEnabled BT.neg BT.pos = z≤n
differenceEnabled BT.zero BT.neg = s≤s (z≤n)
differenceEnabled BT.zero BT.zero = z≤n
differenceEnabled BT.zero BT.pos = z≤n
differenceEnabled BT.pos BT.neg = s≤s (s≤s (z≤n))
differenceEnabled BT.pos BT.zero = s≤s (z≤n)
differenceEnabled BT.pos BT.pos = z≤n

siteDifference : B.Site → B.Site → Signed.SignedMultiplicity × Signed.SignedMultiplicity
siteDifference a b =
  signedDifference (Chart.row (Chart.encode a)) (Chart.row (Chart.encode b)) ,
  signedDifference (Chart.column (Chart.encode a)) (Chart.column (Chart.encode b))

siteDifferenceReverse : ∀ a b →
  siteDifference b a ≡
  (Signed.negateMultiplicity (proj₁ (siteDifference a b)) ,
   Signed.negateMultiplicity (proj₂ (siteDifference a b)))
siteDifferenceReverse a b = cong₂ _,_
  (differenceReverses (Chart.row (Chart.encode a)) (Chart.row (Chart.encode b)))
  (differenceReverses (Chart.column (Chart.encode a)) (Chart.column (Chart.encode b)))

-- RETIRED as geometry: synthetic five-gate scheduler used only for the
-- bounded arithmetic fixture. This maps control tags to site readouts;
-- it is not an embedding, a geometric subdivision or the actual relay.
-- See relayObservedRole and native orbit transport below for the correction.
stageRole : R.Stage → R.Role
stageRole R.invitation = R.sign
stageRole R.psalmody = R.sign
stageRole R.reading = R.object
stageRole R.canticle = R.interpretant
stageRole R.dismissal = R.sign

stageSite : B.T12 → R.Stage → B.Site
stageSite t s = readRole (stageRole s) (B.configuration t)

gateDifference : B.T12 → R.Stage → Signed.SignedMultiplicity × Signed.SignedMultiplicity
gateDifference t s = siteDifference (stageSite t s) (stageSite t (A.advance s))

gateSignObject : ∀ t → gateDifference t R.psalmody ≡
  siteDifference (readRole R.sign (B.configuration t)) (readRole R.object (B.configuration t))
gateSignObject t = refl

gateObjectInterpretant : ∀ t → gateDifference t R.reading ≡
  siteDifference (readRole R.object (B.configuration t)) (readRole R.interpretant (B.configuration t))
gateObjectInterpretant t = refl

gateInterpretantSign : ∀ t → gateDifference t R.canticle ≡
  siteDifference (readRole R.interpretant (B.configuration t)) (readRole R.sign (B.configuration t))
gateInterpretantSign t = refl

-- Reverse the actual directed step, not the drawn geometry.
gateReverse : ∀ t s →
  siteDifference (stageSite t (A.advance s)) (stageSite t s) ≡
  (Signed.negateMultiplicity (proj₁ (gateDifference t s)) ,
   Signed.negateMultiplicity (proj₂ (gateDifference t s)))
gateReverse t s = siteDifferenceReverse (stageSite t s) (stageSite t (A.advance s))

-- The actual QEF predicates, face evidence and external publication are
-- NOT supplied by numeric guards. Numeric realization is independently
-- replayed on this finite selected carrier in the accompanying Python.

-- The geometric hexagram folds by identifying equal ROLE ports, not
-- independent data values. Its converse edges then reverse the forward
-- edges in the common three-role carrier. Five gates subdivide this cycle
-- with two identity-on-site control transitions.
pairedPortSameRole : ∀ r →
  R.Vertex.role (R.edgeStart (R.conversePair r)) ≡
  R.Vertex.role (R.edgeEnd (R.conversePair r))
pairedPortSameRole r = refl

converseEdgeReversesForward : ∀ r →
  (R.Vertex.role (R.edgeStart (R.triangleEdge R.converse r)) ,
   R.Vertex.role (R.edgeEnd (R.triangleEdge R.converse r))) ≡
  (R.Vertex.role (R.edgeEnd (R.triangleEdge R.forward (R.previousRole r))) ,
   R.Vertex.role (R.edgeStart (R.triangleEdge R.forward (R.previousRole r))))
converseEdgeReversesForward r = cong (λ x → x , R.previousRole r)
  (sym (R.forwardAfterConverse r))

openingKeepsSite : ∀ t → stageSite t (A.advance R.invitation) ≡ stageSite t R.invitation
openingKeepsSite t = refl

handoffKeepsSite : ∀ t → stageSite t (A.advance R.dismissal) ≡ stageSite t R.dismissal
handoffKeepsSite t = refl

-- Synthetic scheduler only: operational orientation under the chosen fixture.
-- Not intrinsic geometric or semantic selection; use the original donor rotation below.
-- Direct runs the selected forward path; counter runs its reciprocal
-- path on the image. This differs from the earlier independent chart
-- lift, which advances both orientation fibres in the same direction.
operationalStageStep : A.OrientedStage → A.OrientedStage
operationalStageStep (s , O.direct) = A.advance s , O.direct
operationalStageStep (s , O.counter) = A.retreat s , O.counter

operationalStageUndo : A.OrientedStage → A.OrientedStage
operationalStageUndo (s , O.direct) = A.retreat s , O.direct
operationalStageUndo (s , O.counter) = A.advance s , O.counter

operationalUndoStep : ∀ x → operationalStageUndo (operationalStageStep x) ≡ x
operationalUndoStep (s , O.direct) = cong (λ z → z , O.direct) (A.retreatAdvance s)
operationalUndoStep (s , O.counter) = cong (λ z → z , O.counter) (A.advanceRetreat s)

operationalStepUndo : ∀ x → operationalStageStep (operationalStageUndo x) ≡ x
operationalStepUndo (s , O.direct) = cong (λ z → z , O.direct) (A.advanceRetreat s)
operationalStepUndo (s , O.counter) = cong (λ z → z , O.counter) (A.retreatAdvance s)

operationalNextSite : B.T12 → A.OrientedStage → B.Site
operationalNextSite t x = stageSite t (proj₁ (operationalStageStep x))

-- At Reading the original antipodal centre collapses both orientations,
-- but the actual directed traversal sends Object to Interpretant or Sign.
-- All twelve genuine donor configurations separate those two endpoints.
readingOrientationsSeparateActualSite : ∀ t →
  operationalNextSite t (R.reading , O.direct) ≡
  operationalNextSite t (R.reading , O.counter) → ⊥
readingOrientationsSeparateActualSite B.t0 ()
readingOrientationsSeparateActualSite B.t1 ()
readingOrientationsSeparateActualSite B.t2 ()
readingOrientationsSeparateActualSite B.t3 ()
readingOrientationsSeparateActualSite B.t4 ()
readingOrientationsSeparateActualSite B.t5 ()
readingOrientationsSeparateActualSite B.t6 ()
readingOrientationsSeparateActualSite B.t7 ()
readingOrientationsSeparateActualSite B.t8 ()
readingOrientationsSeparateActualSite B.t9 ()
readingOrientationsSeparateActualSite B.t10 ()
readingOrientationsSeparateActualSite B.t11 ()

rawCannotDriveActualTraversal : (t : B.T12) → (f : A.Nine → B.Site) →
  (∀ x → f (A.raw x) ≡ operationalNextSite t x) → ⊥
rawCannotDriveActualTraversal t f comm =
  readingOrientationsSeparateActualSite t
    (trans (sym (comm (R.reading , O.direct)))
      (trans (cong f A.readingCollapses) (comm (R.reading , O.counter))))

pointedDrivesActualTraversal : B.T12 → P.PointedNonary10 → B.Site
pointedDrivesActualTraversal t x = operationalNextSite t (A.decodePointed x)

pointedTraversalExact : ∀ t x →
  pointedDrivesActualTraversal t (A.encodePointed x) ≡ operationalNextSite t x
pointedTraversalExact t x = cong (operationalNextSite t) (A.decodeEncodePointed x)

-- Strict two-microstep one-hot numeric realization in the Python owner:
-- entry consumes source site primes plus stage tag; marker 71^k encodes
-- the pending row. Exit rules use descending marker exponents. This is
-- the exponent-guard first-applicable proof, not a generic prime theorem.
data MacroControl : Set where
  boundaryControl : R.Stage → MacroControl
  intermediateControl : Nat → MacroControl

markerRank : R.Stage → Nat
markerRank R.invitation = 1
markerRank R.psalmody = 2
markerRank R.reading = 3
markerRank R.canticle = 4
markerRank R.dismissal = 5

markerRules : List R.Stage
markerRules = R.dismissal ∷ R.canticle ∷ R.reading ∷ R.psalmody ∷ R.invitation ∷ []

markerApplies : MacroControl → R.Stage → Set
markerApplies (boundaryControl _) _ = ⊥
markerApplies (intermediateControl n) s = markerRank s ≤ n

markerApply : MacroControl → R.Stage → MacroControl
markerApply _ s = boundaryControl (A.advance s)

notMarkerFit : ∀ {n m} → n < m → m ≤ n → ⊥
notMarkerFit p q = strictSelf (≤-trans p q)

markerExitSelects : ∀ s →
  FRACTRAN.FirstApplicableStep markerApplies markerApply markerRules
    (intermediateControl (markerRank s)) (boundaryControl (A.advance s))
markerExitSelects R.invitation = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.choose-head ≤-refl))))
markerExitSelects R.psalmody = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.choose-head ≤-refl)))
markerExitSelects R.reading = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (z≤n)))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (z≤n)))))) (FRACTRAN.choose-head ≤-refl))
markerExitSelects R.canticle = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))) (FRACTRAN.choose-head ≤-refl)
markerExitSelects R.dismissal = FRACTRAN.choose-head ≤-refl

-- No lower-priority exit is incorrectly selected just because its
-- denominator divides the marker. Actual integer replay checks this.

------------------------------------------------------------------------
-- Populate the literal existing two-pants seam with the SAME source
-- payload, rather than giving its three outputs role names only.
-- Finite payload transport (not smooth pants or an inferred channel wave).
------------------------------------------------------------------------

record RoutedValue (channel : Pants.BranchChannel) (Value : Set) : Set where
  constructor routedValue
  field
    payload : Value
open RoutedValue public

routeSource : B.Triple B.Site → RoutedValue Pants.coarseChannel3 (B.Triple B.Site)
routeSource = routedValue

outerPayloadSplit :
  RoutedValue (Pants.coarseInput Pants.outerOneToTwo) (B.Triple B.Site) →
  RoutedValue Pants.selectedChannel2 (B.Site × B.Site) ×
  RoutedValue Pants.remainderChannel1 B.Site
outerPayloadSplit (routedValue (B.triple s o i)) =
  routedValue (s , o) , routedValue i

innerPayloadInput :
  RoutedValue Pants.selectedChannel2 (B.Site × B.Site) →
  RoutedValue (Pants.coarseInput Pants.innerOneToTwo) (B.Site × B.Site)
innerPayloadInput (routedValue v) = routedValue v

payloadMatchesSeam : ∀ v →
  payload (innerPayloadInput v) ≡ payload v
payloadMatchesSeam (routedValue v) = refl

-- The underlying selected channel seam uses ALL five original interface
-- checks; the payload equality above is a further actual same-data check.
selectedPayloadInterface : Pants.InterfaceMatch
  Pants.selectedChannel2 (Pants.coarseInput Pants.innerOneToTwo)
selectedPayloadInterface = Seam.seamInterface Seam.canonicalPantsGluing

innerPayloadSplit :
  RoutedValue (Pants.coarseInput Pants.innerOneToTwo) (B.Site × B.Site) →
  RoutedValue Pants.fineChannelA B.Site × RoutedValue Pants.fineChannelB B.Site
innerPayloadSplit (routedValue (s , o)) = routedValue s , routedValue o

RoutedLeaves : Set
RoutedLeaves = RoutedValue (roleChannel R.sign) B.Site ×
  (RoutedValue (roleChannel R.object) B.Site × RoutedValue (roleChannel R.interpretant) B.Site)

routedLeaves : B.Triple B.Site → RoutedLeaves
routedLeaves x with outerPayloadSplit (routeSource x)
... | pair , last with innerPayloadSplit (innerPayloadInput pair)
... | a , b = a , (b , last)

readLeaves : RoutedLeaves → B.Triple B.Site
readLeaves (routedValue s , (routedValue o , routedValue i)) = B.triple s o i

readRoutedLeaves : ∀ x → readLeaves (routedLeaves x) ≡ x
readRoutedLeaves (B.triple s o i) = refl

-- The actual output of the glued pants is consumed by the earlier
-- synthesis and Grothendieck descent, not an unrelated example.
pantsSpokenBoundary : B.Triple B.Site → Cell.CompatibleThreeCellTrialecticBoundary
pantsSpokenBoundary x = spokenBoundary (readLeaves (routedLeaves x))

pantsSpokenExact : ∀ x → pantsSpokenBoundary x ≡ spokenBoundary x
pantsSpokenExact x = cong spokenBoundary (readRoutedLeaves x)

pantsCarry : (d : Nat) (x : B.Triple B.Site) (f : Face.TriadicFaceRelation) →
  Carry.TrialecticCellCarryStep d
    (Groth.mediatedStructuredState (canticleSection (pantsSpokenBoundary x) f))
    (Groth.toSecondOrderCellGluing (canticleSection (pantsSpokenBoundary x) f))
pantsCarry d x f = dismissalCarry d (pantsSpokenBoundary x) f

pantsCarryReadback : ∀ d x f →
  recoverSpoken (Cell.structuredBoundary (Carry.retainedSource (pantsCarry d x f))) ≡ x
pantsCarryReadback d x f = trans
  (readingReadback (readLeaves (routedLeaves x))) (readRoutedLeaves x)


------------------------------------------------------------------------
-- Geometry correction, 2026-12-14. Original owners precede December QEF:
-- TrialecticAttachedTwoCellExact (5424f3c7), cyclic coherence (d4e5a91d),
-- forward/reverse cocycle (89ef810a/de0ed65b), original 12 orbit
-- (66a9e7e8). The QEF stage-to-site fixture above is NOT a spatial
-- subdivision, evidence relay, or a semantic mediation law.
--
-- The actual geometry is the orbit of WHOLE ordered configurations.
-- We reuse the actual donor rotation, site chart and T^3 cells.
------------------------------------------------------------------------

siteDistanceSquared : B.Site → B.Site → Nat
siteDistanceSquared a b =
  let x = Chart.encode a
      y = Chart.encode b
      gap = λ u v → (u ∸ v) + (v ∸ u)
      r = gap (tritExponent (Chart.row x)) (tritExponent (Chart.row y))
      c = gap (tritExponent (Chart.column x)) (tritExponent (Chart.column y))
  in r * r + c * c

configurationDistanceSquared : B.Triple B.Site → B.Triple B.Site → Nat
configurationDistanceSquared (B.triple a b c) (B.triple x y z) =
  siteDistanceSquared a x + (siteDistanceSquared b y + siteDistanceSquared c z)

cyclicSum : ∀ a b c → a + (b + c) ≡ b + (c + a)
cyclicSum a b c = trans (+-comm a (b + c)) (+-assoc b c a)

-- All three chords in the actual ordered six-coordinate product have
-- the same squared length. No assumption about planar noncollinearity.
configurationEquilateral : ∀ x →
  configurationDistanceSquared x (B.rotate x) ≡
  configurationDistanceSquared (B.rotate x) (B.rotate (B.rotate x))
configurationEquilateral (B.triple a b c) =
  cyclicSum (siteDistanceSquared a b) (siteDistanceSquared b c) (siteDistanceSquared c a)

configurationThirdChord : ∀ x →
  configurationDistanceSquared x (B.rotate x) ≡
  configurationDistanceSquared (B.rotate (B.rotate x)) x
configurationThirdChord (B.triple a b c) =
  sym (cyclicSum (siteDistanceSquared c a) (siteDistanceSquared a b) (siteDistanceSquared b c))

phaseChordSquared : B.T12 → Nat
phaseChordSquared t = configurationDistanceSquared
  (B.configuration t) (B.configuration (B.shift4 t))

phaseChordPositive : ∀ t → 0 < phaseChordSquared t
phaseChordPositive B.t0 = s≤s z≤n
phaseChordPositive B.t1 = s≤s z≤n
phaseChordPositive B.t2 = s≤s z≤n
phaseChordPositive B.t3 = s≤s z≤n
phaseChordPositive B.t4 = s≤s z≤n
phaseChordPositive B.t5 = s≤s z≤n
phaseChordPositive B.t6 = s≤s z≤n
phaseChordPositive B.t7 = s≤s z≤n
phaseChordPositive B.t8 = s≤s z≤n
phaseChordPositive B.t9 = s≤s z≤n
phaseChordPositive B.t10 = s≤s z≤n
phaseChordPositive B.t11 = s≤s z≤n

-- Twice the absolute planar area, via the shoelace formula on the
-- translated (0,1,2)^2 chart. Contrast it with the positive 6D chord.
siteRow siteColumn : B.Site → Nat
siteRow s = tritExponent (Chart.row (Chart.encode s))
siteColumn s = tritExponent (Chart.column (Chart.encode s))

planarTwiceArea : B.Triple B.Site → Nat
planarTwiceArea (B.triple a b c) =
  let p = siteRow a * siteColumn b + siteRow b * siteColumn c + siteRow c * siteColumn a
      q = siteColumn a * siteRow b + siteColumn b * siteRow c + siteColumn c * siteRow a
  in (p ∸ q) + (q ∸ p)

phaseAreaAndChord : B.T12 → Nat × Nat
phaseAreaAndChord t = planarTwiceArea (B.configuration t) , phaseChordSquared t

expectedAreaAndChord : B.T12 → Nat × Nat
expectedAreaAndChord B.t0 = 0 , 12
expectedAreaAndChord B.t1 = 2 , 8
expectedAreaAndChord B.t2 = 0 , 12
expectedAreaAndChord B.t3 = 2 , 8
expectedAreaAndChord B.t4 = 0 , 12
expectedAreaAndChord B.t5 = 2 , 8
expectedAreaAndChord B.t6 = 0 , 12
expectedAreaAndChord B.t7 = 2 , 8
expectedAreaAndChord B.t8 = 0 , 12
expectedAreaAndChord B.t9 = 2 , 8
expectedAreaAndChord B.t10 = 0 , 12
expectedAreaAndChord B.t11 = 2 , 8
actualAreaAndChord : ∀ t → phaseAreaAndChord t ≡ expectedAreaAndChord t
actualAreaAndChord B.t0 = refl
actualAreaAndChord B.t1 = refl
actualAreaAndChord B.t2 = refl
actualAreaAndChord B.t3 = refl
actualAreaAndChord B.t4 = refl
actualAreaAndChord B.t5 = refl
actualAreaAndChord B.t6 = refl
actualAreaAndChord B.t7 = refl
actualAreaAndChord B.t8 = refl
actualAreaAndChord B.t9 = refl
actualAreaAndChord B.t10 = refl
actualAreaAndChord B.t11 = refl

-- The real triadic chart transport is +4 and -4 on the donor orbit.
-- Existing cyclic dialectic rotation acts on the whole original state.
configurationCell : B.Triple B.Site → Cell.CellDialectic
configurationCell (B.triple a b c) = Cell.cell-dialectic (siteCell a) (siteCell b) (siteCell c)

configurationCellRotation : ∀ x →
  configurationCell (B.rotate x) ≡ Coh.rotateCell (configurationCell x)
configurationCellRotation (B.triple a b c) = refl

orbitChart : B.T12 → Cell.CellDialectic
orbitChart t = configurationCell (B.configuration t)

orbitChartForward : ∀ t →
  orbitChart (B.shift4 t) ≡ Coh.rotateCell (orbitChart t)
orbitChartForward t = trans (cong configurationCell (B.rotateConfiguration t))
  (configurationCellRotation (B.configuration t))

orbitChartConverse : ∀ t →
  orbitChart (B.shift4 (B.shift4 t)) ≡ Coh.rotateCellTwice (orbitChart t)
orbitChartConverse t = trans (orbitChartForward (B.shift4 t))
  (cong Coh.rotateCell (orbitChartForward t))

orbitChartClosure : ∀ t →
  orbitChart (B.shift4 (B.shift4 (B.shift4 t))) ≡ orbitChart t
orbitChartClosure t = cong orbitChart (B.phase3 t)

-- The phase chord is NOT the continuous path. There is an actual
-- four-step donor path, with every step a unit edge of the original grid.
orbitUnitStep : ∀ t →
  Fabric.HypervoxelAdjacent (siteCell (B.orbit t)) (siteCell (B.orbit (B.next t)))
orbitUnitStep B.t0 = Fabric.adjacentY Fabric.negToZero
orbitUnitStep B.t1 = Fabric.adjacentX Fabric.negToZero
orbitUnitStep B.t2 = Fabric.adjacentX Fabric.zeroToPos
orbitUnitStep B.t3 = Fabric.adjacentY Fabric.zeroToPos
orbitUnitStep B.t4 = Fabric.adjacentX Fabric.posToZero
orbitUnitStep B.t5 = Fabric.adjacentX Fabric.zeroToNeg
orbitUnitStep B.t6 = Fabric.adjacentY Fabric.posToZero
orbitUnitStep B.t7 = Fabric.adjacentX Fabric.negToZero
orbitUnitStep B.t8 = Fabric.adjacentX Fabric.zeroToPos
orbitUnitStep B.t9 = Fabric.adjacentY Fabric.zeroToNeg
orbitUnitStep B.t10 = Fabric.adjacentX Fabric.posToZero
orbitUnitStep B.t11 = Fabric.adjacentX Fabric.zeroToNeg

fourNativeSteps : ∀ t → iterate B.next 4 t ≡ B.shift4 t
fourNativeSteps B.t0 = refl
fourNativeSteps B.t1 = refl
fourNativeSteps B.t2 = refl
fourNativeSteps B.t3 = refl
fourNativeSteps B.t4 = refl
fourNativeSteps B.t5 = refl
fourNativeSteps B.t6 = refl
fourNativeSteps B.t7 = refl
fourNativeSteps B.t8 = refl
fourNativeSteps B.t9 = refl
fourNativeSteps B.t10 = refl
fourNativeSteps B.t11 = refl
fourNativeReverseSteps : ∀ t → iterate previous 4 t ≡ B.shift4 (B.shift4 t)
fourNativeReverseSteps B.t0 = refl
fourNativeReverseSteps B.t1 = refl
fourNativeReverseSteps B.t2 = refl
fourNativeReverseSteps B.t3 = refl
fourNativeReverseSteps B.t4 = refl
fourNativeReverseSteps B.t5 = refl
fourNativeReverseSteps B.t6 = refl
fourNativeReverseSteps B.t7 = refl
fourNativeReverseSteps B.t8 = refl
fourNativeReverseSteps B.t9 = refl
fourNativeReverseSteps B.t10 = refl
fourNativeReverseSteps B.t11 = refl

shiftFourCommutesNext : ∀ t → B.shift4 (B.next t) ≡ B.next (B.shift4 t)
shiftFourCommutesNext B.t0 = refl
shiftFourCommutesNext B.t1 = refl
shiftFourCommutesNext B.t2 = refl
shiftFourCommutesNext B.t3 = refl
shiftFourCommutesNext B.t4 = refl
shiftFourCommutesNext B.t5 = refl
shiftFourCommutesNext B.t6 = refl
shiftFourCommutesNext B.t7 = refl
shiftFourCommutesNext B.t8 = refl
shiftFourCommutesNext B.t9 = refl
shiftFourCommutesNext B.t10 = refl
shiftFourCommutesNext B.t11 = refl

rolePhase : B.T12 → R.Role → B.T12
rolePhase t R.sign = t
rolePhase t R.object = B.shift4 t
rolePhase t R.interpretant = B.shift4 (B.shift4 t)

rolePhaseSite : ∀ t r → readRole r (B.configuration t) ≡ B.orbit (rolePhase t r)
rolePhaseSite t R.sign = refl
rolePhaseSite t R.object = refl
rolePhaseSite t R.interpretant = refl

rolePhaseNext : ∀ t r → rolePhase (B.next t) r ≡ B.next (rolePhase t r)
rolePhaseNext t R.sign = refl
rolePhaseNext t R.object = shiftFourCommutesNext t
rolePhaseNext t R.interpretant = trans
  (cong B.shift4 (shiftFourCommutesNext t)) (shiftFourCommutesNext (B.shift4 t))

allStrandsUnitStep : ∀ t r → Fabric.HypervoxelAdjacent
  (siteCell (readRole r (B.configuration t)))
  (siteCell (readRole r (B.configuration (B.next t))))
allStrandsUnitStep t r
  rewrite rolePhaseSite t r | rolePhaseSite (B.next t) r | rolePhaseNext t r =
  orbitUnitStep (rolePhase t r)

nativeSignedStep : B.T12 → R.Role → Signed.SignedMultiplicity × Signed.SignedMultiplicity
nativeSignedStep t r = siteDifference
  (readRole r (B.configuration t)) (readRole r (B.configuration (B.next t)))

nativeSignedReverse : ∀ t r → siteDifference
  (readRole r (B.configuration (B.next t))) (readRole r (B.configuration t)) ≡
  (Signed.negateMultiplicity (proj₁ (nativeSignedStep t r)) ,
   Signed.negateMultiplicity (proj₂ (nativeSignedStep t r)))
nativeSignedReverse t r = siteDifferenceReverse
  (readRole r (B.configuration t)) (readRole r (B.configuration (B.next t)))

-- Only the three middle stage labels identify a relational role.
-- Opening and handoff are evidence transitions, NOT new geometric sites.
-- The existing R.Relay constructors own their admissibility.
relayObservedRole : R.Stage → Maybe R.Role
relayObservedRole R.invitation = nothing
relayObservedRole R.psalmody = just R.sign
relayObservedRole R.reading = just R.object
relayObservedRole R.canticle = just R.interpretant
relayObservedRole R.dismissal = nothing

relayRoleSite : B.T12 → R.Stage → Maybe B.Site
relayRoleSite t s with relayObservedRole s
... | nothing = nothing
... | just r = just (readRole r (B.configuration t))

openingNoSpatialVertex : ∀ t → relayRoleSite t R.invitation ≡ nothing
openingNoSpatialVertex t = refl

handoffNoSpatialVertex : ∀ t → relayRoleSite t R.dismissal ≡ nothing
handoffNoSpatialVertex t = refl

roleFiveNotFixed : ∀ r → iterate R.nextRole 5 r ≡ r → ⊥
roleFiveNotFixed R.sign ()
roleFiveNotFixed R.object ()
roleFiveNotFixed R.interpretant ()

noUniformStageRoleAdvance : (f : R.Stage → R.Role) →
  (∀ s → f (A.advance s) ≡ R.nextRole (f s)) → ⊥
noUniformStageRoleAdvance f commute =
  roleFiveNotFixed (f R.invitation)
    (sym (iterateNaturality f A.advance R.nextRole commute 5 R.invitation))

------------------------------------------------------------------------
-- Actual antipodal quotient graph of native unit edges. Its adjacency is
-- exactly K_{2,3}, not a C5. The partition is axes vs centre+diagonals.
-- Every quotient edge has literal original grid witnesses; no invented
-- intermediate vertices, and no claim that a shortest lift is canonical.
------------------------------------------------------------------------

siteClass : B.Site → Antipode.AntipodalClass9
siteClass s = Antipode.classifyAntipodal9
  (toSSP (Chart.row (Chart.encode s))) (toSSP (Chart.column (Chart.encode s)))

classColour : Antipode.AntipodalClass9 → Bool
classColour Antipode.centre9 = false
classColour Antipode.firstAxis9 = true
classColour Antipode.secondAxis9 = true
classColour Antipode.sameSignDiagonal9 = false
classColour Antipode.oppositeSignDiagonal9 = false

flipColour : Bool → Bool
flipColour true = false
flipColour false = true

nativeUnitFlips : ∀ a b → siteDistanceSquared a b ≡ 1 →
  classColour (siteClass b) ≡ flipColour (classColour (siteClass a))
nativeUnitFlips B.TL B.TL ()
nativeUnitFlips B.TL B.TM eq = refl
nativeUnitFlips B.TL B.TR ()
nativeUnitFlips B.TL B.ML eq = refl
nativeUnitFlips B.TL B.MM ()
nativeUnitFlips B.TL B.MR ()
nativeUnitFlips B.TL B.BL ()
nativeUnitFlips B.TL B.BM ()
nativeUnitFlips B.TL B.BR ()
nativeUnitFlips B.TM B.TL eq = refl
nativeUnitFlips B.TM B.TM ()
nativeUnitFlips B.TM B.TR eq = refl
nativeUnitFlips B.TM B.ML ()
nativeUnitFlips B.TM B.MM eq = refl
nativeUnitFlips B.TM B.MR ()
nativeUnitFlips B.TM B.BL ()
nativeUnitFlips B.TM B.BM ()
nativeUnitFlips B.TM B.BR ()
nativeUnitFlips B.TR B.TL ()
nativeUnitFlips B.TR B.TM eq = refl
nativeUnitFlips B.TR B.TR ()
nativeUnitFlips B.TR B.ML ()
nativeUnitFlips B.TR B.MM ()
nativeUnitFlips B.TR B.MR eq = refl
nativeUnitFlips B.TR B.BL ()
nativeUnitFlips B.TR B.BM ()
nativeUnitFlips B.TR B.BR ()
nativeUnitFlips B.ML B.TL eq = refl
nativeUnitFlips B.ML B.TM ()
nativeUnitFlips B.ML B.TR ()
nativeUnitFlips B.ML B.ML ()
nativeUnitFlips B.ML B.MM eq = refl
nativeUnitFlips B.ML B.MR ()
nativeUnitFlips B.ML B.BL eq = refl
nativeUnitFlips B.ML B.BM ()
nativeUnitFlips B.ML B.BR ()
nativeUnitFlips B.MM B.TL ()
nativeUnitFlips B.MM B.TM eq = refl
nativeUnitFlips B.MM B.TR ()
nativeUnitFlips B.MM B.ML eq = refl
nativeUnitFlips B.MM B.MM ()
nativeUnitFlips B.MM B.MR eq = refl
nativeUnitFlips B.MM B.BL ()
nativeUnitFlips B.MM B.BM eq = refl
nativeUnitFlips B.MM B.BR ()
nativeUnitFlips B.MR B.TL ()
nativeUnitFlips B.MR B.TM ()
nativeUnitFlips B.MR B.TR eq = refl
nativeUnitFlips B.MR B.ML ()
nativeUnitFlips B.MR B.MM eq = refl
nativeUnitFlips B.MR B.MR ()
nativeUnitFlips B.MR B.BL ()
nativeUnitFlips B.MR B.BM ()
nativeUnitFlips B.MR B.BR eq = refl
nativeUnitFlips B.BL B.TL ()
nativeUnitFlips B.BL B.TM ()
nativeUnitFlips B.BL B.TR ()
nativeUnitFlips B.BL B.ML eq = refl
nativeUnitFlips B.BL B.MM ()
nativeUnitFlips B.BL B.MR ()
nativeUnitFlips B.BL B.BL ()
nativeUnitFlips B.BL B.BM eq = refl
nativeUnitFlips B.BL B.BR ()
nativeUnitFlips B.BM B.TL ()
nativeUnitFlips B.BM B.TM ()
nativeUnitFlips B.BM B.TR ()
nativeUnitFlips B.BM B.ML ()
nativeUnitFlips B.BM B.MM eq = refl
nativeUnitFlips B.BM B.MR ()
nativeUnitFlips B.BM B.BL eq = refl
nativeUnitFlips B.BM B.BM ()
nativeUnitFlips B.BM B.BR eq = refl
nativeUnitFlips B.BR B.TL ()
nativeUnitFlips B.BR B.TM ()
nativeUnitFlips B.BR B.TR ()
nativeUnitFlips B.BR B.ML ()
nativeUnitFlips B.BR B.MM ()
nativeUnitFlips B.BR B.MR eq = refl
nativeUnitFlips B.BR B.BL ()
nativeUnitFlips B.BR B.BM eq = refl
nativeUnitFlips B.BR B.BR ()

record UnitClassEdge (a b : Antipode.AntipodalClass9) : Set where
  constructor unit-class-edge
  field
    startSite endSite : B.Site
    startClass : siteClass startSite ≡ a
    endClass : siteClass endSite ≡ b
    unitDistance : siteDistanceSquared startSite endSite ≡ 1

classEdgeColour : ∀ {a b} → UnitClassEdge a b →
  classColour b ≡ flipColour (classColour a)
classEdgeColour (unit-class-edge u v eu ev d) =
  trans (sym (cong classColour ev))
    (trans (nativeUnitFlips u v d) (cong flipColour (cong classColour eu)))

classEdgeFromColour : ∀ a b →
  classColour b ≡ flipColour (classColour a) → UnitClassEdge a b
classEdgeFromColour Antipode.centre9 Antipode.centre9 ()
classEdgeFromColour Antipode.centre9 Antipode.firstAxis9 eq =
  unit-class-edge B.MM B.BM refl refl refl
classEdgeFromColour Antipode.centre9 Antipode.secondAxis9 eq =
  unit-class-edge B.MM B.MR refl refl refl
classEdgeFromColour Antipode.centre9 Antipode.sameSignDiagonal9 ()
classEdgeFromColour Antipode.centre9 Antipode.oppositeSignDiagonal9 ()
classEdgeFromColour Antipode.firstAxis9 Antipode.centre9 eq =
  unit-class-edge B.BM B.MM refl refl refl
classEdgeFromColour Antipode.firstAxis9 Antipode.firstAxis9 ()
classEdgeFromColour Antipode.firstAxis9 Antipode.secondAxis9 ()
classEdgeFromColour Antipode.firstAxis9 Antipode.sameSignDiagonal9 eq =
  unit-class-edge B.BM B.BR refl refl refl
classEdgeFromColour Antipode.firstAxis9 Antipode.oppositeSignDiagonal9 eq =
  unit-class-edge B.BM B.BL refl refl refl
classEdgeFromColour Antipode.secondAxis9 Antipode.centre9 eq =
  unit-class-edge B.MR B.MM refl refl refl
classEdgeFromColour Antipode.secondAxis9 Antipode.firstAxis9 ()
classEdgeFromColour Antipode.secondAxis9 Antipode.secondAxis9 ()
classEdgeFromColour Antipode.secondAxis9 Antipode.sameSignDiagonal9 eq =
  unit-class-edge B.MR B.BR refl refl refl
classEdgeFromColour Antipode.secondAxis9 Antipode.oppositeSignDiagonal9 eq =
  unit-class-edge B.MR B.TR refl refl refl
classEdgeFromColour Antipode.sameSignDiagonal9 Antipode.centre9 ()
classEdgeFromColour Antipode.sameSignDiagonal9 Antipode.firstAxis9 eq =
  unit-class-edge B.BR B.BM refl refl refl
classEdgeFromColour Antipode.sameSignDiagonal9 Antipode.secondAxis9 eq =
  unit-class-edge B.BR B.MR refl refl refl
classEdgeFromColour Antipode.sameSignDiagonal9 Antipode.sameSignDiagonal9 ()
classEdgeFromColour Antipode.sameSignDiagonal9 Antipode.oppositeSignDiagonal9 ()
classEdgeFromColour Antipode.oppositeSignDiagonal9 Antipode.centre9 ()
classEdgeFromColour Antipode.oppositeSignDiagonal9 Antipode.firstAxis9 eq =
  unit-class-edge B.BL B.BM refl refl refl
classEdgeFromColour Antipode.oppositeSignDiagonal9 Antipode.secondAxis9 eq =
  unit-class-edge B.BL B.ML refl refl refl
classEdgeFromColour Antipode.oppositeSignDiagonal9 Antipode.sameSignDiagonal9 ()
classEdgeFromColour Antipode.oppositeSignDiagonal9 Antipode.oppositeSignDiagonal9 ()

data UnitClassPath : Nat → Antipode.AntipodalClass9 → Antipode.AntipodalClass9 → Set where
  unitPathNil : ∀ {a} → UnitClassPath 0 a a
  unitPathCons : ∀ {n a b c} → UnitClassEdge a b →
    UnitClassPath n b c → UnitClassPath (suc n) a c

iterateFlipShift : ∀ n b →
  iterate flipColour n (flipColour b) ≡ flipColour (iterate flipColour n b)
iterateFlipShift zero b = refl
iterateFlipShift (suc n) b = cong flipColour (iterateFlipShift n b)

unitPathColour : ∀ {n a b} → UnitClassPath n a b →
  classColour b ≡ iterate flipColour n (classColour a)
unitPathColour unitPathNil = refl
unitPathColour (unitPathCons {n = n} {a = a} e p) =
  trans (unitPathColour p)
    (trans (cong (iterate flipColour n) (classEdgeColour e))
      (iterateFlipShift n (classColour a)))

flipFiveNotFixed : ∀ b → b ≡ iterate flipColour 5 b → ⊥
flipFiveNotFixed true ()
flipFiveNotFixed false ()

noFiveEdgeClosedClassWalk : ∀ {a} → UnitClassPath 5 a a → ⊥
noFiveEdgeClosedClassWalk {a} p = flipFiveNotFixed (classColour a) (unitPathColour p)

-- Explicit old chosen assignment fails even before a closed walk.
noPsalmodyReadingUnit : UnitClassEdge (A.stageClass R.psalmody)
  (A.stageClass R.reading) → ⊥
noPsalmodyReadingUnit e = impossible (classEdgeColour e)
  where impossible : false ≡ true → ⊥
        impossible ()

noReadingCanticleUnit : UnitClassEdge (A.stageClass R.reading)
  (A.stageClass R.canticle) → ⊥
noReadingCanticleUnit e = impossible (classEdgeColour e)
  where impossible : false ≡ true → ⊥
        impossible ()

noDismissalInvitationUnit : UnitClassEdge (A.stageClass R.dismissal)
  (A.stageClass R.invitation) → ⊥
noDismissalInvitationUnit e = impossible (classEdgeColour e)
  where impossible : true ≡ false → ⊥
        impossible ()


------------------------------------------------------------------------
-- Native full-configuration FRACTRAN admission. Six coordinate pairs
-- of complementary valuations (total 2), one phase pair (total 11),
-- and one internal marker. No stageRole assignment or semantic tokens.
-- The original 15 SSP lanes suffice without adding a geometric vertex.
------------------------------------------------------------------------

complementGuardExact : ∀ {a b c d : Nat} →
  a + c ≡ b + d → a ≤ b → c ≤ d → a ≡ b
complementGuardExact {a} {b} {c} {d} sums ab cd =
  ≤-antisym ab (+-cancelʳ-≤ d b a
    (subst (λ n → n ≤ a + d) sums (+-mono-≤ ≤-refl cd)))

tritComplement : BT.Trit → Nat
tritComplement BT.neg = 2
tritComplement BT.zero = 1
tritComplement BT.pos = 0

tritPairSum : ∀ a → tritExponent a + tritComplement a ≡ 2
tritPairSum BT.neg = refl
tritPairSum BT.zero = refl
tritPairSum BT.pos = refl

tritExponentInjective : ∀ {a b} → tritExponent a ≡ tritExponent b → a ≡ b
tritExponentInjective {BT.neg} {BT.neg} eq = refl
tritExponentInjective {BT.neg} {BT.zero} ()
tritExponentInjective {BT.neg} {BT.pos} ()
tritExponentInjective {BT.zero} {BT.neg} ()
tritExponentInjective {BT.zero} {BT.zero} eq = refl
tritExponentInjective {BT.zero} {BT.pos} ()
tritExponentInjective {BT.pos} {BT.neg} ()
tritExponentInjective {BT.pos} {BT.zero} ()
tritExponentInjective {BT.pos} {BT.pos} eq = refl

TritPairGuard : BT.Trit → BT.Trit → Set
TritPairGuard a b = (tritExponent a ≤ tritExponent b) ×
  (tritComplement a ≤ tritComplement b)

tritPairExact : ∀ {a b} → TritPairGuard a b → a ≡ b
tritPairExact {a} {b} (lo , hi) =
  tritExponentInjective (complementGuardExact
    (trans (tritPairSum a) (sym (tritPairSum b))) lo hi)

phaseRankIndex : B.T12 → Nat
phaseRankIndex B.t0 = 0
phaseRankIndex B.t1 = 1
phaseRankIndex B.t2 = 2
phaseRankIndex B.t3 = 3
phaseRankIndex B.t4 = 4
phaseRankIndex B.t5 = 5
phaseRankIndex B.t6 = 6
phaseRankIndex B.t7 = 7
phaseRankIndex B.t8 = 8
phaseRankIndex B.t9 = 9
phaseRankIndex B.t10 = 10
phaseRankIndex B.t11 = 11

phaseFromIndex : Nat → Maybe B.T12
phaseFromIndex 0 = just B.t0
phaseFromIndex 1 = just B.t1
phaseFromIndex 2 = just B.t2
phaseFromIndex 3 = just B.t3
phaseFromIndex 4 = just B.t4
phaseFromIndex 5 = just B.t5
phaseFromIndex 6 = just B.t6
phaseFromIndex 7 = just B.t7
phaseFromIndex 8 = just B.t8
phaseFromIndex 9 = just B.t9
phaseFromIndex 10 = just B.t10
phaseFromIndex 11 = just B.t11
phaseFromIndex _ = nothing

phaseIndexReadback : ∀ t → phaseFromIndex (phaseRankIndex t) ≡ just t
phaseIndexReadback B.t0 = refl
phaseIndexReadback B.t1 = refl
phaseIndexReadback B.t2 = refl
phaseIndexReadback B.t3 = refl
phaseIndexReadback B.t4 = refl
phaseIndexReadback B.t5 = refl
phaseIndexReadback B.t6 = refl
phaseIndexReadback B.t7 = refl
phaseIndexReadback B.t8 = refl
phaseIndexReadback B.t9 = refl
phaseIndexReadback B.t10 = refl
phaseIndexReadback B.t11 = refl

phaseRankInjective : ∀ {t u} → phaseRankIndex t ≡ phaseRankIndex u → t ≡ u
phaseRankInjective {t} {u} eq = justInjective
  (trans (sym (phaseIndexReadback t)) (trans (cong phaseFromIndex eq) (phaseIndexReadback u)))

phaseComplement : B.T12 → Nat
phaseComplement t = 11 ∸ phaseRankIndex t

phasePairSum : ∀ t → phaseRankIndex t + phaseComplement t ≡ 11
phasePairSum B.t0 = refl
phasePairSum B.t1 = refl
phasePairSum B.t2 = refl
phasePairSum B.t3 = refl
phasePairSum B.t4 = refl
phasePairSum B.t5 = refl
phasePairSum B.t6 = refl
phasePairSum B.t7 = refl
phasePairSum B.t8 = refl
phasePairSum B.t9 = refl
phasePairSum B.t10 = refl
phasePairSum B.t11 = refl

PhasePairGuard : B.T12 → B.T12 → Set
PhasePairGuard t u = (phaseRankIndex t ≤ phaseRankIndex u) ×
  (phaseComplement t ≤ phaseComplement u)

phasePairExact : ∀ {t u} → PhasePairGuard t u → t ≡ u
phasePairExact {t} {u} (lo , hi) =
  phaseRankInjective (complementGuardExact
    (trans (phasePairSum t) (sym (phasePairSum u))) lo hi)

SitePairGuard : B.Site → B.Site → Set
SitePairGuard a b =
  TritPairGuard (Chart.row (Chart.encode a)) (Chart.row (Chart.encode b)) ×
  TritPairGuard (Chart.column (Chart.encode a)) (Chart.column (Chart.encode b))

sitePairGuardExact : ∀ {a b} → SitePairGuard a b → a ≡ b
sitePairGuardExact {a} {b} (r , c) =
  Chart.chartInjective {a} {b} (cong₂ Chart.point (tritPairExact r) (tritPairExact c))

ConfigPairGuard : B.Triple B.Site → B.Triple B.Site → Set
ConfigPairGuard (B.triple a b c) (B.triple x y z) =
  SitePairGuard a x × (SitePairGuard b y × SitePairGuard c z)

configPairGuardExact : ∀ {a b} → ConfigPairGuard a b → a ≡ b
configPairGuardExact {B.triple a b c} {B.triple x y z} (p , (q , r))
  rewrite sitePairGuardExact {a} {x} p | sitePairGuardExact {b} {y} q |
    sitePairGuardExact {c} {z} r = refl

-- Actual entry rule consumes ALL six signed coordinate pairs and phase
-- pair. Within the fixed-sum domain, divisibility cannot admit a wrong
-- configuration, even if the original sites happen to repeat.
nativeEntryExact : ∀ {t u x} →
  PhasePairGuard t u × ConfigPairGuard (B.configuration t) x →
  (t ≡ u) × (B.configuration t ≡ x)
nativeEntryExact {t} {u} {x} (p , q) =
  phasePairExact {t} {u} p , configPairGuardExact {B.configuration t} {x} q

-- Native phase marker is derived from the actual 12-row table. The
-- first-applicable exit proof uses original FRACDASH semantics.
data NativeMacroControl : Set where
  nativeBoundary : B.T12 → NativeMacroControl
  nativeIntermediate : Nat → NativeMacroControl

nativeMarkerRank : B.T12 → Nat
nativeMarkerRank t = suc (phaseRankIndex t)

nativeMarkerRules : List B.T12
nativeMarkerRules = B.t11 ∷ B.t10 ∷ B.t9 ∷ B.t8 ∷ B.t7 ∷ B.t6 ∷ B.t5 ∷ B.t4 ∷ B.t3 ∷ B.t2 ∷ B.t1 ∷ B.t0 ∷ []

nativeMarkerApplies : NativeMacroControl → B.T12 → Set
nativeMarkerApplies (nativeBoundary _) _ = ⊥
nativeMarkerApplies (nativeIntermediate n) t = nativeMarkerRank t ≤ n

nativeMarkerApply : NativeMacroControl → B.T12 → NativeMacroControl
nativeMarkerApply _ t = nativeBoundary (B.next t)

nativeMarkerExitSelects : ∀ t →
  FRACTRAN.FirstApplicableStep nativeMarkerApplies nativeMarkerApply nativeMarkerRules
    (nativeIntermediate (nativeMarkerRank t)) (nativeBoundary (B.next t))
nativeMarkerExitSelects B.t0 = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (z≤n)))) (FRACTRAN.choose-head ≤-refl)))))))))))
nativeMarkerExitSelects B.t1 = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (z≤n))))) (FRACTRAN.choose-head ≤-refl))))))))))
nativeMarkerExitSelects B.t2 = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (z≤n)))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (z≤n)))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (z≤n)))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (z≤n)))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (z≤n)))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (z≤n)))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (z≤n)))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (z≤n)))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (z≤n)))))) (FRACTRAN.choose-head ≤-refl)))))))))
nativeMarkerExitSelects B.t3 = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))) (FRACTRAN.choose-head ≤-refl))))))))
nativeMarkerExitSelects B.t4 = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))) (FRACTRAN.choose-head ≤-refl)))))))
nativeMarkerExitSelects B.t5 = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))))) (FRACTRAN.choose-head ≤-refl))))))
nativeMarkerExitSelects B.t6 = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))))) (FRACTRAN.choose-head ≤-refl)))))
nativeMarkerExitSelects B.t7 = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))))))) (FRACTRAN.choose-head ≤-refl))))
nativeMarkerExitSelects B.t8 = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))))))) (FRACTRAN.choose-head ≤-refl)))
nativeMarkerExitSelects B.t9 = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))))))))) (FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n))))))))))))) (FRACTRAN.choose-head ≤-refl))
nativeMarkerExitSelects B.t10 = FRACTRAN.skip-head (notMarkerFit (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (z≤n)))))))))))))) (FRACTRAN.choose-head ≤-refl)
nativeMarkerExitSelects B.t11 = FRACTRAN.choose-head ≤-refl

-- Source-level guard and priority results above. Actual integer fractions
-- and complete forward/reverse trajectories checked by check_qef_geometry.py.
-- No assertion of arbitrary-integer admission or full protocol execution.


-- Discrete closed transport is the original 12-phase cycle, not the
-- proposed five-stage scheduler. Do not infer continuous framing from
-- this endpoint equality (original Framing owner still applies).
nativeTwelveStepClosure : ∀ t → iterate B.next 12 t ≡ t
nativeTwelveStepClosure B.t0 = refl
nativeTwelveStepClosure B.t1 = refl
nativeTwelveStepClosure B.t2 = refl
nativeTwelveStepClosure B.t3 = refl
nativeTwelveStepClosure B.t4 = refl
nativeTwelveStepClosure B.t5 = refl
nativeTwelveStepClosure B.t6 = refl
nativeTwelveStepClosure B.t7 = refl
nativeTwelveStepClosure B.t8 = refl
nativeTwelveStepClosure B.t9 = refl
nativeTwelveStepClosure B.t10 = refl
nativeTwelveStepClosure B.t11 = refl

nativeTwelveStepConfigurationClosure : ∀ t →
  B.configuration (iterate B.next 12 t) ≡ B.configuration t
nativeTwelveStepConfigurationClosure t = cong B.configuration (nativeTwelveStepClosure t)

nativeFourStepAddress : ∀ t →
  configurationAddress (iterate B.next 4 t) ≡ configurationAddress (B.shift4 t)
nativeFourStepAddress t = cong configurationAddress (fourNativeSteps t)

nativeReverseFourStepAddress : ∀ t →
  configurationAddress (iterate previous 4 t) ≡
  configurationAddress (B.shift4 (B.shift4 t))
nativeReverseFourStepAddress t = cong configurationAddress (fourNativeReverseSteps t)


------------------------------------------------------------------------
-- Fourth pass: original C3 character chart and actual pentagram path.
-- Johl Brown/DASHI original antipodal-five and C3/369; supplied HTML
-- selects C -> first axis -> same diagonal -> second axis -> opposite
-- diagonal -> C. This is a selected composite-edge graph, NOT a
-- pentagon of unit edges and NOT a single C3 generator.
-- Terras / Serre / Barraclough-Wilson attribution retained in Fourier.
------------------------------------------------------------------------

phaseOfSSP : SSP.SSPTrit → C3.C3Phase
phaseOfSSP SSP.sspNegOne = Fourier.zetaSquared
phaseOfSSP SSP.sspZero = Fourier.one
phaseOfSSP SSP.sspPosOne = Fourier.zeta

sspOfPhase : C3.C3Phase → SSP.SSPTrit
sspOfPhase C3.phase0 = SSP.sspZero
sspOfPhase C3.phase1 = SSP.sspPosOne
sspOfPhase C3.phase2 = SSP.sspNegOne

sspPhaseReadback : ∀ t → sspOfPhase (phaseOfSSP t) ≡ t
sspPhaseReadback SSP.sspNegOne = refl
sspPhaseReadback SSP.sspZero = refl
sspPhaseReadback SSP.sspPosOne = refl

phaseSSPReadback : ∀ p → phaseOfSSP (sspOfPhase p) ≡ p
phaseSSPReadback C3.phase0 = refl
phaseSSPReadback C3.phase1 = refl
phaseSSPReadback C3.phase2 = refl

phaseAntipode : ∀ t →
  phaseOfSSP (Antipode.strictAntipode t) ≡ C3.conjugatePhase (phaseOfSSP t)
phaseAntipode SSP.sspNegOne = refl
phaseAntipode SSP.sspZero = refl
phaseAntipode SSP.sspPosOne = refl

-- Reuse the recursive word carrier and original antipode, for every depth.
-- 0 is the additive identity; 1 is its multiplicative character image.
phaseWord : ∀ {n} → Depth.Word n → Vec.Vec C3.C3Phase n
phaseWord = Vec.map phaseOfSSP

sspWord : ∀ {n} → Vec.Vec C3.C3Phase n → Depth.Word n
sspWord = Vec.map sspOfPhase

sspWordReadback : ∀ {n} (w : Depth.Word n) → sspWord (phaseWord w) ≡ w
sspWordReadback Vec.[] = refl
sspWordReadback (t Vec.∷ w)
  rewrite sspPhaseReadback t | sspWordReadback w = refl

phaseWordReadback : ∀ {n} (w : Vec.Vec C3.C3Phase n) → phaseWord (sspWord w) ≡ w
phaseWordReadback Vec.[] = refl
phaseWordReadback (p Vec.∷ w)
  rewrite phaseSSPReadback p | phaseWordReadback w = refl

phaseWordAntipode : ∀ {n} (w : Depth.Word n) →
  phaseWord (Depth.negateWord w) ≡ Vec.map C3.conjugatePhase (phaseWord w)
phaseWordAntipode Vec.[] = refl
phaseWordAntipode (t Vec.∷ w)
  rewrite phaseAntipode t | phaseWordAntipode w = refl

PhasePair : Set
PhasePair = C3.C3Phase × C3.C3Phase

pairPhases : A.Nine → PhasePair
pairPhases (x , y) = phaseOfSSP x , phaseOfSSP y

phasePairSSP : PhasePair → A.Nine
phasePairSSP (x , y) = sspOfPhase x , sspOfPhase y

phasePairReadback : ∀ p → phasePairSSP (pairPhases p) ≡ p
phasePairReadback (x , y) = cong₂ _,_ (sspPhaseReadback x) (sspPhaseReadback y)

sspPairReadback : ∀ p → pairPhases (phasePairSSP p) ≡ p
sspPairReadback (x , y) = cong₂ _,_ (phaseSSPReadback x) (phaseSSPReadback y)

conjugatePair : PhasePair → PhasePair
conjugatePair (x , y) = C3.conjugatePhase x , C3.conjugatePhase y

pairAntipodeSquare : ∀ p → pairPhases (A.anti p) ≡ conjugatePair (pairPhases p)
pairAntipodeSquare (x , y) = cong₂ _,_ (phaseAntipode x) (phaseAntipode y)

-- Consume the original exact SYMBOLIC Monster phase square, not the
-- conditional actual-appraisal normalizer premise.
monsterPairSquare : ∀ (p : PhasePair) →
  (Fourier.phaseToMonster (proj₁ (conjugatePair p)) ,
   Fourier.phaseToMonster (proj₂ (conjugatePair p))) ≡
  (MonsterPhase.transportPhase MonsterPhase.invertsGenerator (Fourier.phaseToMonster (proj₁ p)) ,
   MonsterPhase.transportPhase MonsterPhase.invertsGenerator (Fourier.phaseToMonster (proj₂ p)))
monsterPairSquare (x , y) = cong₂ _,_
  (Fourier.monsterInversionIntertwinesConjugation x)
  (Fourier.monsterInversionIntertwinesConjugation y)

-- Four character directions. Exactly one character vanishes at a
-- noncentral direction, all four at the centre. The actual five classes
-- are recovered without a drawing or arbitrary five-label permutation.
phaseIsOne : C3.C3Phase → Bool
phaseIsOne C3.phase0 = true
phaseIsOne C3.phase1 = false
phaseIsOne C3.phase2 = false

neutralMask : A.Nine → List Bool
neutralMask p with pairPhases p
... | x , y =
  phaseIsOne x ∷ phaseIsOne y ∷
  phaseIsOne (C3.multiplyPhase x y) ∷
  phaseIsOne (C3.multiplyPhase x (C3.conjugatePhase y)) ∷ []

classNeutralMask : Antipode.AntipodalClass9 → List Bool
classNeutralMask Antipode.centre9 = true ∷ true ∷ true ∷ true ∷ []
classNeutralMask Antipode.firstAxis9 = false ∷ true ∷ false ∷ false ∷ []
classNeutralMask Antipode.secondAxis9 = true ∷ false ∷ false ∷ false ∷ []
classNeutralMask Antipode.sameSignDiagonal9 = false ∷ false ∷ false ∷ true ∷ []
classNeutralMask Antipode.oppositeSignDiagonal9 = false ∷ false ∷ true ∷ false ∷ []

neutralMaskFactors : ∀ p → neutralMask p ≡ classNeutralMask (A.classify p)
neutralMaskFactors (SSP.sspNegOne , SSP.sspNegOne) = refl
neutralMaskFactors (SSP.sspNegOne , SSP.sspZero) = refl
neutralMaskFactors (SSP.sspNegOne , SSP.sspPosOne) = refl
neutralMaskFactors (SSP.sspZero , SSP.sspNegOne) = refl
neutralMaskFactors (SSP.sspZero , SSP.sspZero) = refl
neutralMaskFactors (SSP.sspZero , SSP.sspPosOne) = refl
neutralMaskFactors (SSP.sspPosOne , SSP.sspNegOne) = refl
neutralMaskFactors (SSP.sspPosOne , SSP.sspZero) = refl
neutralMaskFactors (SSP.sspPosOne , SSP.sspPosOne) = refl

classFromNeutralMask : List Bool → Maybe Antipode.AntipodalClass9
classFromNeutralMask (true ∷ true ∷ true ∷ true ∷ []) = just Antipode.centre9
classFromNeutralMask (false ∷ true ∷ false ∷ false ∷ []) = just Antipode.firstAxis9
classFromNeutralMask (true ∷ false ∷ false ∷ false ∷ []) = just Antipode.secondAxis9
classFromNeutralMask (false ∷ false ∷ false ∷ true ∷ []) = just Antipode.sameSignDiagonal9
classFromNeutralMask (false ∷ false ∷ true ∷ false ∷ []) = just Antipode.oppositeSignDiagonal9
classFromNeutralMask _ = nothing

maskClassReadback : ∀ c → classFromNeutralMask (classNeutralMask c) ≡ just c
maskClassReadback Antipode.centre9 = refl
maskClassReadback Antipode.firstAxis9 = refl
maskClassReadback Antipode.secondAxis9 = refl
maskClassReadback Antipode.sameSignDiagonal9 = refl
maskClassReadback Antipode.oppositeSignDiagonal9 = refl

maskReadback : ∀ p → classFromNeutralMask (neutralMask p) ≡ just (A.classify p)
maskReadback p = trans (cong classFromNeutralMask (neutralMaskFactors p))
  (maskClassReadback (A.classify p))

maskComplete : ∀ p q → neutralMask p ≡ neutralMask q → A.classify p ≡ A.classify q
maskComplete p q eq = justInjective
  (trans (sym (maskReadback p)) (trans (cong classFromNeutralMask eq) (maskReadback q)))

maskInvariant : ∀ p q → A.classify p ≡ A.classify q → neutralMask p ≡ neutralMask q
maskInvariant p q eq = trans (neutralMaskFactors p)
  (trans (cong classNeutralMask eq) (sym (neutralMaskFactors q)))

-- Independent coordinate phases commute; their product observer need
-- not distinguish states. A diagonal closure is NOT a scalar rotation.
rowPhaseShift : C3.C3Phase → PhasePair → PhasePair
rowPhaseShift a (x , y) = C3.multiplyPhase a x , y

columnPhaseShift : C3.C3Phase → PhasePair → PhasePair
columnPhaseShift b (x , y) = x , C3.multiplyPhase b y

coordinatePhaseSquare : ∀ a b p →
  rowPhaseShift a (columnPhaseShift b p) ≡
  columnPhaseShift b (rowPhaseShift a p)
coordinatePhaseSquare a b (x , y) = refl

diagonalPhaseStep : PhasePair → PhasePair
diagonalPhaseStep p = rowPhaseShift Fourier.zeta (columnPhaseShift Fourier.zetaSquared p)

diagonalPhaseUndo : PhasePair → PhasePair
diagonalPhaseUndo p = rowPhaseShift Fourier.zetaSquared (columnPhaseShift Fourier.zeta p)

phaseProduct : PhasePair → C3.C3Phase
phaseProduct (x , y) = C3.multiplyPhase x y

diagonalPhaseNeutral : ∀ p → phaseProduct (diagonalPhaseStep p) ≡ phaseProduct p
diagonalPhaseNeutral (C3.phase0 , C3.phase0) = refl
diagonalPhaseNeutral (C3.phase0 , C3.phase1) = refl
diagonalPhaseNeutral (C3.phase0 , C3.phase2) = refl
diagonalPhaseNeutral (C3.phase1 , C3.phase0) = refl
diagonalPhaseNeutral (C3.phase1 , C3.phase1) = refl
diagonalPhaseNeutral (C3.phase1 , C3.phase2) = refl
diagonalPhaseNeutral (C3.phase2 , C3.phase0) = refl
diagonalPhaseNeutral (C3.phase2 , C3.phase1) = refl
diagonalPhaseNeutral (C3.phase2 , C3.phase2) = refl

diagonalPhaseRoundTrip : ∀ p → diagonalPhaseUndo (diagonalPhaseStep p) ≡ p
diagonalPhaseRoundTrip (C3.phase0 , C3.phase0) = refl
diagonalPhaseRoundTrip (C3.phase0 , C3.phase1) = refl
diagonalPhaseRoundTrip (C3.phase0 , C3.phase2) = refl
diagonalPhaseRoundTrip (C3.phase1 , C3.phase0) = refl
diagonalPhaseRoundTrip (C3.phase1 , C3.phase1) = refl
diagonalPhaseRoundTrip (C3.phase1 , C3.phase2) = refl
diagonalPhaseRoundTrip (C3.phase2 , C3.phase0) = refl
diagonalPhaseRoundTrip (C3.phase2 , C3.phase1) = refl
diagonalPhaseRoundTrip (C3.phase2 , C3.phase2) = refl

sitePhases : B.Site → PhasePair
sitePhases s = pairPhases
  (toSSP (Chart.row (Chart.encode s)) , toSSP (Chart.column (Chart.encode s)))

-- Literal original t6 -> t7 -> t8. The other commuting corner is MR.
nativeClosureFirst : sitePhases (B.orbit B.t7) ≡
  columnPhaseShift Fourier.zetaSquared (sitePhases (B.orbit B.t6))
nativeClosureFirst = refl

nativeClosureSecond : sitePhases (B.orbit B.t8) ≡
  rowPhaseShift Fourier.zeta (sitePhases (B.orbit B.t7))
nativeClosureSecond = refl

nativeClosureDiagonal : sitePhases (B.orbit B.t8) ≡
  diagonalPhaseStep (sitePhases (B.orbit B.t6))
nativeClosureDiagonal = trans nativeClosureSecond (cong (rowPhaseShift Fourier.zeta) nativeClosureFirst)

nativeClosureOtherCorner : sitePhases B.MR ≡
  rowPhaseShift Fourier.zeta (sitePhases (B.orbit B.t6))
nativeClosureOtherCorner = refl

nativeClosureOtherPath : sitePhases (B.orbit B.t8) ≡
  columnPhaseShift Fourier.zetaSquared (sitePhases B.MR)
nativeClosureOtherPath = refl

nativeClosureScalarSame : phaseProduct (sitePhases (B.orbit B.t8)) ≡
  phaseProduct (sitePhases (B.orbit B.t6))
nativeClosureScalarSame =
  trans (cong phaseProduct nativeClosureDiagonal)
    (diagonalPhaseNeutral (sitePhases (B.orbit B.t6)))

nativeClosureSitesDifferent : B.orbit B.t6 ≡ B.orbit B.t8 → ⊥
nativeClosureSitesDifferent ()

------------------------------------------------------------------------
-- Two actual mirror half-orbits, each 5 macro edges / 6 native ticks.
-- Excluded phases t1 and t7 are retained INTERMEDIATE phases, not
-- deleted state information. The scheduler is selected, not a new
-- intrinsic symmetry of the raw quotient.
------------------------------------------------------------------------

nativeMacroActive : B.T12 → Bool
nativeMacroActive B.t0 = true
nativeMacroActive B.t1 = false
nativeMacroActive B.t2 = true
nativeMacroActive B.t3 = true
nativeMacroActive B.t4 = true
nativeMacroActive B.t5 = true
nativeMacroActive B.t6 = true
nativeMacroActive B.t7 = false
nativeMacroActive B.t8 = true
nativeMacroActive B.t9 = true
nativeMacroActive B.t10 = true
nativeMacroActive B.t11 = true

nativeMacroStep : B.T12 → B.T12
nativeMacroStep B.t0 = B.t2
nativeMacroStep B.t1 = B.t1
nativeMacroStep B.t2 = B.t3
nativeMacroStep B.t3 = B.t4
nativeMacroStep B.t4 = B.t5
nativeMacroStep B.t5 = B.t6
nativeMacroStep B.t6 = B.t8
nativeMacroStep B.t7 = B.t7
nativeMacroStep B.t8 = B.t9
nativeMacroStep B.t9 = B.t10
nativeMacroStep B.t10 = B.t11
nativeMacroStep B.t11 = B.t0

nativeMacroBack : B.T12 → B.T12
nativeMacroBack B.t0 = B.t11
nativeMacroBack B.t1 = B.t1
nativeMacroBack B.t2 = B.t0
nativeMacroBack B.t3 = B.t2
nativeMacroBack B.t4 = B.t3
nativeMacroBack B.t5 = B.t4
nativeMacroBack B.t6 = B.t5
nativeMacroBack B.t7 = B.t7
nativeMacroBack B.t8 = B.t6
nativeMacroBack B.t9 = B.t8
nativeMacroBack B.t10 = B.t9
nativeMacroBack B.t11 = B.t10

nativeMacroLength : B.T12 → Nat
nativeMacroLength B.t0 = 2
nativeMacroLength B.t1 = 0
nativeMacroLength B.t2 = 1
nativeMacroLength B.t3 = 1
nativeMacroLength B.t4 = 1
nativeMacroLength B.t5 = 1
nativeMacroLength B.t6 = 2
nativeMacroLength B.t7 = 0
nativeMacroLength B.t8 = 1
nativeMacroLength B.t9 = 1
nativeMacroLength B.t10 = 1
nativeMacroLength B.t11 = 1

nativeMacroExpansion : ∀ t → iterate B.next (nativeMacroLength t) t ≡ nativeMacroStep t
nativeMacroExpansion B.t0 = refl
nativeMacroExpansion B.t1 = refl
nativeMacroExpansion B.t2 = refl
nativeMacroExpansion B.t3 = refl
nativeMacroExpansion B.t4 = refl
nativeMacroExpansion B.t5 = refl
nativeMacroExpansion B.t6 = refl
nativeMacroExpansion B.t7 = refl
nativeMacroExpansion B.t8 = refl
nativeMacroExpansion B.t9 = refl
nativeMacroExpansion B.t10 = refl
nativeMacroExpansion B.t11 = refl

nativeMacroReverseExpansion : ∀ t →
  iterate previous (nativeMacroLength (nativeMacroBack t)) t ≡ nativeMacroBack t
nativeMacroReverseExpansion B.t0 = refl
nativeMacroReverseExpansion B.t1 = refl
nativeMacroReverseExpansion B.t2 = refl
nativeMacroReverseExpansion B.t3 = refl
nativeMacroReverseExpansion B.t4 = refl
nativeMacroReverseExpansion B.t5 = refl
nativeMacroReverseExpansion B.t6 = refl
nativeMacroReverseExpansion B.t7 = refl
nativeMacroReverseExpansion B.t8 = refl
nativeMacroReverseExpansion B.t9 = refl
nativeMacroReverseExpansion B.t10 = refl
nativeMacroReverseExpansion B.t11 = refl

nativeMacroUndo : ∀ t → nativeMacroBack (nativeMacroStep t) ≡ t
nativeMacroUndo B.t0 = refl
nativeMacroUndo B.t1 = refl
nativeMacroUndo B.t2 = refl
nativeMacroUndo B.t3 = refl
nativeMacroUndo B.t4 = refl
nativeMacroUndo B.t5 = refl
nativeMacroUndo B.t6 = refl
nativeMacroUndo B.t7 = refl
nativeMacroUndo B.t8 = refl
nativeMacroUndo B.t9 = refl
nativeMacroUndo B.t10 = refl
nativeMacroUndo B.t11 = refl

nativeMacroRedo : ∀ t → nativeMacroStep (nativeMacroBack t) ≡ t
nativeMacroRedo B.t0 = refl
nativeMacroRedo B.t1 = refl
nativeMacroRedo B.t2 = refl
nativeMacroRedo B.t3 = refl
nativeMacroRedo B.t4 = refl
nativeMacroRedo B.t5 = refl
nativeMacroRedo B.t6 = refl
nativeMacroRedo B.t7 = refl
nativeMacroRedo B.t8 = refl
nativeMacroRedo B.t9 = refl
nativeMacroRedo B.t10 = refl
nativeMacroRedo B.t11 = refl

nativeMacroActivePreserved : ∀ t → nativeMacroActive (nativeMacroStep t) ≡ nativeMacroActive t
nativeMacroActivePreserved B.t0 = refl
nativeMacroActivePreserved B.t1 = refl
nativeMacroActivePreserved B.t2 = refl
nativeMacroActivePreserved B.t3 = refl
nativeMacroActivePreserved B.t4 = refl
nativeMacroActivePreserved B.t5 = refl
nativeMacroActivePreserved B.t6 = refl
nativeMacroActivePreserved B.t7 = refl
nativeMacroActivePreserved B.t8 = refl
nativeMacroActivePreserved B.t9 = refl
nativeMacroActivePreserved B.t10 = refl
nativeMacroActivePreserved B.t11 = refl

nativeMacroFiveMirror : ∀ t → nativeMacroActive t ≡ true →
  iterate nativeMacroStep 5 t ≡ Mirror.shift6 t
nativeMacroFiveMirror B.t0 _ = refl
nativeMacroFiveMirror B.t1 ()
nativeMacroFiveMirror B.t2 _ = refl
nativeMacroFiveMirror B.t3 _ = refl
nativeMacroFiveMirror B.t4 _ = refl
nativeMacroFiveMirror B.t5 _ = refl
nativeMacroFiveMirror B.t6 _ = refl
nativeMacroFiveMirror B.t7 ()
nativeMacroFiveMirror B.t8 _ = refl
nativeMacroFiveMirror B.t9 _ = refl
nativeMacroFiveMirror B.t10 _ = refl
nativeMacroFiveMirror B.t11 _ = refl

nativeMacroTen : ∀ t → iterate nativeMacroStep 10 t ≡ t
nativeMacroTen B.t0 = refl
nativeMacroTen B.t1 = refl
nativeMacroTen B.t2 = refl
nativeMacroTen B.t3 = refl
nativeMacroTen B.t4 = refl
nativeMacroTen B.t5 = refl
nativeMacroTen B.t6 = refl
nativeMacroTen B.t7 = refl
nativeMacroTen B.t8 = refl
nativeMacroTen B.t9 = refl
nativeMacroTen B.t10 = refl
nativeMacroTen B.t11 = refl

nativeMirrorDifferent : ∀ t → Mirror.shift6 t ≡ t → ⊥
nativeMirrorDifferent B.t0 ()
nativeMirrorDifferent B.t1 ()
nativeMirrorDifferent B.t2 ()
nativeMirrorDifferent B.t3 ()
nativeMirrorDifferent B.t4 ()
nativeMirrorDifferent B.t5 ()
nativeMirrorDifferent B.t6 ()
nativeMirrorDifferent B.t7 ()
nativeMirrorDifferent B.t8 ()
nativeMirrorDifferent B.t9 ()
nativeMirrorDifferent B.t10 ()
nativeMirrorDifferent B.t11 ()

nativeFiveNotFullReturn : ∀ t → nativeMacroActive t ≡ true →
  B.configuration (iterate nativeMacroStep 5 t) ≡ B.configuration t → ⊥
nativeFiveNotFullReturn t active eq =
  nativeMirrorDifferent t (labelledConfigurationInjective
    (trans (sym (cong B.configuration (nativeMacroFiveMirror t active))) eq))

macroClassTrace : Nat → B.T12 → List Antipode.AntipodalClass9
macroClassTrace zero t = siteClass (B.orbit t) ∷ []
macroClassTrace (suc n) t = siteClass (B.orbit t) ∷ macroClassTrace n (nativeMacroStep t)

attachedPentagramCycle : macroClassTrace 5 B.t2 ≡
  Antipode.centre9 ∷ Antipode.firstAxis9 ∷ Antipode.sameSignDiagonal9 ∷
  Antipode.secondAxis9 ∷ Antipode.oppositeSignDiagonal9 ∷ Antipode.centre9 ∷ []
attachedPentagramCycle = refl

mirrorPentagramCycle : macroClassTrace 5 B.t8 ≡
  Antipode.centre9 ∷ Antipode.firstAxis9 ∷ Antipode.oppositeSignDiagonal9 ∷
  Antipode.secondAxis9 ∷ Antipode.sameSignDiagonal9 ∷ Antipode.centre9 ∷ []
mirrorPentagramCycle = refl

-- The full address follows actual native steps, with their original count.
macroAddressExpansion : ∀ t →
  configurationAddress (iterate B.next (nativeMacroLength t) t) ≡
  configurationAddress (nativeMacroStep t)
macroAddressExpansion t = cong configurationAddress (nativeMacroExpansion t)


-- Instantiate the original Zeta StageCommutingSquare rather than adding
-- a parallel abstract square API. Each observation retains full pair data.
phaseAntipodeStageSquare : Square.StageCommutingSquare
  A.Nine A.Nine PhasePair PhasePair
phaseAntipodeStageSquare = record
  { toCoarse = A.anti
  ; toFine = pairPhases
  ; observeCoarse = pairPhases
  ; observeFine = conjugatePair
  ; commute = pairAntipodeSquare }

coordinateStageSquare : (a b : C3.C3Phase) →
  Square.StageCommutingSquare PhasePair PhasePair PhasePair PhasePair
coordinateStageSquare a b = record
  { toCoarse = columnPhaseShift b
  ; toFine = rowPhaseShift a
  ; observeCoarse = rowPhaseShift a
  ; observeFine = columnPhaseShift b
  ; commute = coordinatePhaseSquare a b }

macroAddressStageSquare : Square.StageCommutingSquare
  B.T12 B.T12 B.T12 (V.TernaryAddress 3 2)
macroAddressStageSquare = record
  { toCoarse = λ t → iterate B.next (nativeMacroLength t) t
  ; toFine = nativeMacroStep
  ; observeCoarse = configurationAddress
  ; observeFine = configurationAddress
  ; commute = macroAddressExpansion }

-- Both original halves visit the same five classes, but in mirror
-- orders. Half is a temporal sheet marker, NOT strict spatial antipode.
-- The ten active phase labels are exactly class x half. Inactive t1/t7
-- are native expansion intermediates and are not admitted to this chart.
macroHalf : B.T12 → O.Orientation2
macroHalf B.t0 = O.counter
macroHalf B.t1 = O.direct
macroHalf B.t2 = O.direct
macroHalf B.t3 = O.direct
macroHalf B.t4 = O.direct
macroHalf B.t5 = O.direct
macroHalf B.t6 = O.direct
macroHalf B.t7 = O.counter
macroHalf B.t8 = O.counter
macroHalf B.t9 = O.counter
macroHalf B.t10 = O.counter
macroHalf B.t11 = O.counter

macroClass : B.T12 → Antipode.AntipodalClass9
macroClass t = siteClass (B.orbit t)

MacroChart : Set
MacroChart = Antipode.AntipodalClass9 × O.Orientation2

macroChart : B.T12 → MacroChart
macroChart t = macroClass t , macroHalf t

macroUnchart : MacroChart → B.T12
macroUnchart (Antipode.centre9 , O.direct) = B.t2
macroUnchart (Antipode.centre9 , O.counter) = B.t8
macroUnchart (Antipode.firstAxis9 , O.direct) = B.t3
macroUnchart (Antipode.firstAxis9 , O.counter) = B.t9
macroUnchart (Antipode.sameSignDiagonal9 , O.direct) = B.t4
macroUnchart (Antipode.sameSignDiagonal9 , O.counter) = B.t0
macroUnchart (Antipode.secondAxis9 , O.direct) = B.t5
macroUnchart (Antipode.secondAxis9 , O.counter) = B.t11
macroUnchart (Antipode.oppositeSignDiagonal9 , O.direct) = B.t6
macroUnchart (Antipode.oppositeSignDiagonal9 , O.counter) = B.t10

macroChartActive : ∀ c → nativeMacroActive (macroUnchart c) ≡ true
macroChartActive (Antipode.centre9 , O.direct) = refl
macroChartActive (Antipode.centre9 , O.counter) = refl
macroChartActive (Antipode.firstAxis9 , O.direct) = refl
macroChartActive (Antipode.firstAxis9 , O.counter) = refl
macroChartActive (Antipode.sameSignDiagonal9 , O.direct) = refl
macroChartActive (Antipode.sameSignDiagonal9 , O.counter) = refl
macroChartActive (Antipode.secondAxis9 , O.direct) = refl
macroChartActive (Antipode.secondAxis9 , O.counter) = refl
macroChartActive (Antipode.oppositeSignDiagonal9 , O.direct) = refl
macroChartActive (Antipode.oppositeSignDiagonal9 , O.counter) = refl

macroChartReadback : ∀ c → macroChart (macroUnchart c) ≡ c
macroChartReadback (Antipode.centre9 , O.direct) = refl
macroChartReadback (Antipode.centre9 , O.counter) = refl
macroChartReadback (Antipode.firstAxis9 , O.direct) = refl
macroChartReadback (Antipode.firstAxis9 , O.counter) = refl
macroChartReadback (Antipode.sameSignDiagonal9 , O.direct) = refl
macroChartReadback (Antipode.sameSignDiagonal9 , O.counter) = refl
macroChartReadback (Antipode.secondAxis9 , O.direct) = refl
macroChartReadback (Antipode.secondAxis9 , O.counter) = refl
macroChartReadback (Antipode.oppositeSignDiagonal9 , O.direct) = refl
macroChartReadback (Antipode.oppositeSignDiagonal9 , O.counter) = refl

macroPhaseReadback : ∀ t → nativeMacroActive t ≡ true →
  macroUnchart (macroChart t) ≡ t
macroPhaseReadback B.t0 _ = refl
macroPhaseReadback B.t1 ()
macroPhaseReadback B.t2 _ = refl
macroPhaseReadback B.t3 _ = refl
macroPhaseReadback B.t4 _ = refl
macroPhaseReadback B.t5 _ = refl
macroPhaseReadback B.t6 _ = refl
macroPhaseReadback B.t7 ()
macroPhaseReadback B.t8 _ = refl
macroPhaseReadback B.t9 _ = refl
macroPhaseReadback B.t10 _ = refl
macroPhaseReadback B.t11 _ = refl

-- The original pointed codec is used only as a finite chart. classStage
-- is the OLD label bijection and does not assign liturgical meaning to
-- a phase or declare the mirror half to be strict antipodal orientation.
macroChartPointed : MacroChart → P.PointedNonary10
macroChartPointed (c , h) = A.encodePointed (A.classStage c , h)

macroChartFromStage : A.OrientedStage → MacroChart
macroChartFromStage (s , h) = A.stageClass s , h

pointedMacroChart : P.PointedNonary10 → MacroChart
pointedMacroChart p = macroChartFromStage (A.decodePointed p)

macroPointedReadback : ∀ c → pointedMacroChart (macroChartPointed c) ≡ c
macroPointedReadback (c , h)
  rewrite A.decodeEncodePointed (A.classStage c , h)
        | A.classRoundTrip c = refl

macroChartStageReadback : ∀ x →
  macroChartPointed (macroChartFromStage x) ≡ A.encodePointed x
macroChartStageReadback (s , h) rewrite A.stageRoundTrip s = refl

pointedMacroReadback : ∀ p → macroChartPointed (pointedMacroChart p) ≡ p
pointedMacroReadback p = trans (macroChartStageReadback (A.decodePointed p))
  (A.encodeDecodePointed p)

macroPointedPhase : B.T12 → P.PointedNonary10
macroPointedPhase t = macroChartPointed (macroChart t)

pointedMacroPhase : P.PointedNonary10 → B.T12
pointedMacroPhase p = macroUnchart (pointedMacroChart p)

pointedPhaseReopens : ∀ t → nativeMacroActive t ≡ true →
  pointedMacroPhase (macroPointedPhase t) ≡ t
pointedPhaseReopens t a = trans
  (cong macroUnchart (macroPointedReadback (macroChart t)))
  (macroPhaseReadback t a)

phasePointedReopens : ∀ p → macroPointedPhase (pointedMacroPhase p) ≡ p
phasePointedReopens p = trans
  (cong macroChartPointed (macroChartReadback (pointedMacroChart p)))
  (pointedMacroReadback p)

-- The shared axial class has two different next diagonal classes.
-- This is an actual obstruction to a global five-state scheduler, not
-- the earlier synthetic reading-centre example.
macroClassCannotAdvance : (f : Antipode.AntipodalClass9 → Antipode.AntipodalClass9) →
  (∀ t → nativeMacroActive t ≡ true →
    f (macroClass t) ≡ macroClass (nativeMacroStep t)) → ⊥
macroClassCannotAdvance f comm = distinct
  (trans (sym (comm B.t3 refl)) (comm B.t9 refl))
  where
  distinct : Antipode.sameSignDiagonal9 ≡ Antipode.oppositeSignDiagonal9 → ⊥
  distinct ()

mirrorConfiguration : B.Triple B.Site → B.Triple B.Site
mirrorConfiguration (B.triple a b c) =
  B.triple (Mirror.mirror a) (Mirror.mirror b) (Mirror.mirror c)

nativeConfigurationMirror : ∀ t →
  B.configuration (Mirror.shift6 t) ≡ mirrorConfiguration (B.configuration t)
nativeConfigurationMirror B.t0 = refl
nativeConfigurationMirror B.t1 = refl
nativeConfigurationMirror B.t2 = refl
nativeConfigurationMirror B.t3 = refl
nativeConfigurationMirror B.t4 = refl
nativeConfigurationMirror B.t5 = refl
nativeConfigurationMirror B.t6 = refl
nativeConfigurationMirror B.t7 = refl
nativeConfigurationMirror B.t8 = refl
nativeConfigurationMirror B.t9 = refl
nativeConfigurationMirror B.t10 = refl
nativeConfigurationMirror B.t11 = refl

macroFiveConfigurationMirror : ∀ t → nativeMacroActive t ≡ true →
  B.configuration (iterate nativeMacroStep 5 t) ≡ mirrorConfiguration (B.configuration t)
macroFiveConfigurationMirror t a = trans
  (cong B.configuration (nativeMacroFiveMirror t a))
  (nativeConfigurationMirror t)

-- On the actual ten-state pointed chart, the macro permutation has a
-- genuine inverse. Its selected five-step observation alone is lossy.
pointedNativeAdvance : P.PointedNonary10 → P.PointedNonary10
pointedNativeAdvance p = macroPointedPhase (nativeMacroStep (pointedMacroPhase p))

pointedNativeRetreat : P.PointedNonary10 → P.PointedNonary10
pointedNativeRetreat p = macroPointedPhase (nativeMacroBack (pointedMacroPhase p))

pointedNativeAdvanceActive : ∀ p → nativeMacroActive (nativeMacroStep (pointedMacroPhase p)) ≡ true
pointedNativeAdvanceActive p = trans (nativeMacroActivePreserved (pointedMacroPhase p))
  (macroChartActive (pointedMacroChart p))

pointedNativeInverse : ∀ p → pointedNativeRetreat (pointedNativeAdvance p) ≡ p
pointedNativeInverse p =
  trans (cong (λ t → macroPointedPhase (nativeMacroBack t))
    (pointedPhaseReopens (nativeMacroStep (pointedMacroPhase p)) (pointedNativeAdvanceActive p)))
  (trans (cong macroPointedPhase (nativeMacroUndo (pointedMacroPhase p)))
    (phasePointedReopens p))


nativeMacroBackActivePreserved : ∀ t →
  nativeMacroActive (nativeMacroBack t) ≡ nativeMacroActive t
nativeMacroBackActivePreserved B.t0 = refl
nativeMacroBackActivePreserved B.t1 = refl
nativeMacroBackActivePreserved B.t2 = refl
nativeMacroBackActivePreserved B.t3 = refl
nativeMacroBackActivePreserved B.t4 = refl
nativeMacroBackActivePreserved B.t5 = refl
nativeMacroBackActivePreserved B.t6 = refl
nativeMacroBackActivePreserved B.t7 = refl
nativeMacroBackActivePreserved B.t8 = refl
nativeMacroBackActivePreserved B.t9 = refl
nativeMacroBackActivePreserved B.t10 = refl
nativeMacroBackActivePreserved B.t11 = refl

pointedNativeRetreatActive : ∀ p → nativeMacroActive (nativeMacroBack (pointedMacroPhase p)) ≡ true
pointedNativeRetreatActive p = trans (nativeMacroBackActivePreserved (pointedMacroPhase p))
  (macroChartActive (pointedMacroChart p))

pointedNativeForwardInverse : ∀ p → pointedNativeAdvance (pointedNativeRetreat p) ≡ p
pointedNativeForwardInverse p =
  trans (cong (λ t → macroPointedPhase (nativeMacroStep t))
    (pointedPhaseReopens (nativeMacroBack (pointedMacroPhase p)) (pointedNativeRetreatActive p)))
  (trans (cong macroPointedPhase (nativeMacroRedo (pointedMacroPhase p)))
    (phasePointedReopens p))

actualCentrePointed : macroPointedPhase B.t2 ≡ P.ordinary0
actualCentrePointed = refl

actualMirrorCentrePointed : macroPointedPhase B.t8 ≡ P.completionJ
actualMirrorCentrePointed = refl

------------------------------------------------------------------------
-- The chosen ten-phase transversal is NOT stable under C3 rotation.
-- Transport its macro schedule along each existing role phase instead.
-- The full twelve-phase carrier remains authoritative.
------------------------------------------------------------------------

rolePhaseUndo : B.T12 → R.Role → B.T12
rolePhaseUndo t R.sign = t
rolePhaseUndo t R.object = B.shift4 (B.shift4 t)
rolePhaseUndo t R.interpretant = B.shift4 t

rolePhaseUndoReadback : ∀ t r → rolePhaseUndo (rolePhase t r) r ≡ t
rolePhaseUndoReadback t R.sign = refl
rolePhaseUndoReadback t R.object = B.phase3 t
rolePhaseUndoReadback t R.interpretant = B.phase3 t

rolePhaseReadback : ∀ t r → rolePhase (rolePhaseUndo t r) r ≡ t
rolePhaseReadback t R.sign = refl
rolePhaseReadback t R.object = B.phase3 t
rolePhaseReadback t R.interpretant = B.phase3 t

rolePhaseInjective : ∀ r {t u} → rolePhase t r ≡ rolePhase u r → t ≡ u
rolePhaseInjective r {t} {u} eq =
  trans (sym (rolePhaseUndoReadback t r))
    (trans (cong (λ x → rolePhaseUndo x r) eq) (rolePhaseUndoReadback u r))

rolePhaseShift : ∀ t r → rolePhase (B.shift4 t) r ≡ rolePhase t (R.nextRole r)
rolePhaseShift t R.sign = refl
rolePhaseShift t R.object = refl
rolePhaseShift t R.interpretant = B.phase3 t

roleMacroActive : B.T12 → R.Role → Bool
roleMacroActive t r = nativeMacroActive (rolePhase t r)

roleMacroNext : B.T12 → R.Role → B.T12
roleMacroNext t r = rolePhaseUndo (nativeMacroStep (rolePhase t r)) r

roleMacroBack : B.T12 → R.Role → B.T12
roleMacroBack t r = rolePhaseUndo (nativeMacroBack (rolePhase t r)) r

roleMacroNextSquare : ∀ t r →
  rolePhase (roleMacroNext t r) r ≡ nativeMacroStep (rolePhase t r)
roleMacroNextSquare t r = rolePhaseReadback (nativeMacroStep (rolePhase t r)) r

roleMacroBackSquare : ∀ t r →
  rolePhase (roleMacroBack t r) r ≡ nativeMacroBack (rolePhase t r)
roleMacroBackSquare t r = rolePhaseReadback (nativeMacroBack (rolePhase t r)) r

roleMacroUndo : ∀ t r → roleMacroBack (roleMacroNext t r) r ≡ t
roleMacroUndo t r = rolePhaseInjective r
  (trans (roleMacroBackSquare (roleMacroNext t r) r)
    (trans (cong nativeMacroBack (roleMacroNextSquare t r))
      (nativeMacroUndo (rolePhase t r))))

roleMacroRedo : ∀ t r → roleMacroNext (roleMacroBack t r) r ≡ t
roleMacroRedo t r = rolePhaseInjective r
  (trans (roleMacroNextSquare (roleMacroBack t r) r)
    (trans (cong nativeMacroStep (roleMacroBackSquare t r))
      (nativeMacroRedo (rolePhase t r))))

roleMacroActiveSquare : ∀ t r →
  roleMacroActive (B.shift4 t) r ≡ roleMacroActive t (R.nextRole r)
roleMacroActiveSquare t r = cong nativeMacroActive (rolePhaseShift t r)

roleMacroEquivariance : ∀ t r →
  roleMacroNext (B.shift4 t) r ≡ B.shift4 (roleMacroNext t (R.nextRole r))
roleMacroEquivariance t r = rolePhaseInjective r
  (trans (roleMacroNextSquare (B.shift4 t) r)
    (trans (cong nativeMacroStep (rolePhaseShift t r))
      (trans (sym (roleMacroNextSquare t (R.nextRole r)))
        (sym (rolePhaseShift (roleMacroNext t (R.nextRole r)) r)))))

roleMacroLength : B.T12 → R.Role → Nat
roleMacroLength t r = nativeMacroLength (rolePhase t r)

-- Each role's retained chart is a literal path of the original common
-- dynamics, including zero-length inactive and two-step composite cases.
roleMacroExpansion : ∀ t r →
  iterate B.next (roleMacroLength t r) t ≡ roleMacroNext t r
roleMacroExpansion B.t0 R.sign = refl
roleMacroExpansion B.t0 R.object = refl
roleMacroExpansion B.t0 R.interpretant = refl
roleMacroExpansion B.t1 R.sign = refl
roleMacroExpansion B.t1 R.object = refl
roleMacroExpansion B.t1 R.interpretant = refl
roleMacroExpansion B.t2 R.sign = refl
roleMacroExpansion B.t2 R.object = refl
roleMacroExpansion B.t2 R.interpretant = refl
roleMacroExpansion B.t3 R.sign = refl
roleMacroExpansion B.t3 R.object = refl
roleMacroExpansion B.t3 R.interpretant = refl
roleMacroExpansion B.t4 R.sign = refl
roleMacroExpansion B.t4 R.object = refl
roleMacroExpansion B.t4 R.interpretant = refl
roleMacroExpansion B.t5 R.sign = refl
roleMacroExpansion B.t5 R.object = refl
roleMacroExpansion B.t5 R.interpretant = refl
roleMacroExpansion B.t6 R.sign = refl
roleMacroExpansion B.t6 R.object = refl
roleMacroExpansion B.t6 R.interpretant = refl
roleMacroExpansion B.t7 R.sign = refl
roleMacroExpansion B.t7 R.object = refl
roleMacroExpansion B.t7 R.interpretant = refl
roleMacroExpansion B.t8 R.sign = refl
roleMacroExpansion B.t8 R.object = refl
roleMacroExpansion B.t8 R.interpretant = refl
roleMacroExpansion B.t9 R.sign = refl
roleMacroExpansion B.t9 R.object = refl
roleMacroExpansion B.t9 R.interpretant = refl
roleMacroExpansion B.t10 R.sign = refl
roleMacroExpansion B.t10 R.object = refl
roleMacroExpansion B.t10 R.interpretant = refl
roleMacroExpansion B.t11 R.sign = refl
roleMacroExpansion B.t11 R.object = refl
roleMacroExpansion B.t11 R.interpretant = refl

roleMacroReverseExpansion : ∀ t r →
  iterate previous (roleMacroLength (roleMacroBack t r) r) t ≡ roleMacroBack t r
roleMacroReverseExpansion B.t0 R.sign = refl
roleMacroReverseExpansion B.t0 R.object = refl
roleMacroReverseExpansion B.t0 R.interpretant = refl
roleMacroReverseExpansion B.t1 R.sign = refl
roleMacroReverseExpansion B.t1 R.object = refl
roleMacroReverseExpansion B.t1 R.interpretant = refl
roleMacroReverseExpansion B.t2 R.sign = refl
roleMacroReverseExpansion B.t2 R.object = refl
roleMacroReverseExpansion B.t2 R.interpretant = refl
roleMacroReverseExpansion B.t3 R.sign = refl
roleMacroReverseExpansion B.t3 R.object = refl
roleMacroReverseExpansion B.t3 R.interpretant = refl
roleMacroReverseExpansion B.t4 R.sign = refl
roleMacroReverseExpansion B.t4 R.object = refl
roleMacroReverseExpansion B.t4 R.interpretant = refl
roleMacroReverseExpansion B.t5 R.sign = refl
roleMacroReverseExpansion B.t5 R.object = refl
roleMacroReverseExpansion B.t5 R.interpretant = refl
roleMacroReverseExpansion B.t6 R.sign = refl
roleMacroReverseExpansion B.t6 R.object = refl
roleMacroReverseExpansion B.t6 R.interpretant = refl
roleMacroReverseExpansion B.t7 R.sign = refl
roleMacroReverseExpansion B.t7 R.object = refl
roleMacroReverseExpansion B.t7 R.interpretant = refl
roleMacroReverseExpansion B.t8 R.sign = refl
roleMacroReverseExpansion B.t8 R.object = refl
roleMacroReverseExpansion B.t8 R.interpretant = refl
roleMacroReverseExpansion B.t9 R.sign = refl
roleMacroReverseExpansion B.t9 R.object = refl
roleMacroReverseExpansion B.t9 R.interpretant = refl
roleMacroReverseExpansion B.t10 R.sign = refl
roleMacroReverseExpansion B.t10 R.object = refl
roleMacroReverseExpansion B.t10 R.interpretant = refl
roleMacroReverseExpansion B.t11 R.sign = refl
roleMacroReverseExpansion B.t11 R.object = refl
roleMacroReverseExpansion B.t11 R.interpretant = refl

-- A chart observes a different subset of native phases, not a different
-- physical orbit. The counterexample forbids treating a single selected
-- chart as a C3-stable global subobject.
singleMacroChartNotC3Stable :
  nativeMacroActive (B.shift4 B.t3) ≡ nativeMacroActive B.t3 → ⊥
singleMacroChartNotC3Stable ()

roleMacroAddressSquare : ∀ r →
  Square.StageCommutingSquare B.T12 B.T12 B.T12 (V.TernaryAddress 3 2)
roleMacroAddressSquare r = record
  { toCoarse = λ t → iterate B.next (roleMacroLength t r) t
  ; toFine = λ t → roleMacroNext t r
  ; observeCoarse = configurationAddress
  ; observeFine = configurationAddress
  ; commute = λ t → cong configurationAddress (roleMacroExpansion t r) }

-- Recover the original phase from the actual role-specific pointed
-- chart and the role. This chart does not carry arbitrary braid framing.
rolePointedPhase : B.T12 → R.Role → P.PointedNonary10
rolePointedPhase t r = macroPointedPhase (rolePhase t r)

roleReopenPointed : P.PointedNonary10 → R.Role → B.T12
roleReopenPointed p r = rolePhaseUndo (pointedMacroPhase p) r

rolePointedReadback : ∀ t r → roleMacroActive t r ≡ true →
  roleReopenPointed (rolePointedPhase t r) r ≡ t
rolePointedReadback t r a =
  trans (cong (λ x → rolePhaseUndo x r) (pointedPhaseReopens (rolePhase t r) a))
    (rolePhaseUndoReadback t r)

rolePointedReverseReadback : ∀ p r →
  rolePointedPhase (roleReopenPointed p r) r ≡ p
rolePointedReverseReadback p r =
  trans (cong macroPointedPhase (rolePhaseReadback (pointedMacroPhase p) r))
    (phasePointedReopens p)

rolePointedShift : ∀ t r →
  rolePointedPhase (B.shift4 t) r ≡ rolePointedPhase t (R.nextRole r)
rolePointedShift t r = cong macroPointedPhase (rolePhaseShift t r)


pointedNativeTen : ∀ p → iterate pointedNativeAdvance 10 p ≡ p
pointedNativeTen P.ordinary0 = refl
pointedNativeTen P.ordinary1 = refl
pointedNativeTen P.ordinary2 = refl
pointedNativeTen P.ordinary3 = refl
pointedNativeTen P.ordinary4 = refl
pointedNativeTen P.ordinary5 = refl
pointedNativeTen P.ordinary6 = refl
pointedNativeTen P.ordinary7 = refl
pointedNativeTen P.ordinary8 = refl
pointedNativeTen P.completionJ = refl

pointedNativeFiveNotIdentity : ∀ p → iterate pointedNativeAdvance 5 p ≡ p → ⊥
pointedNativeFiveNotIdentity P.ordinary0 ()
pointedNativeFiveNotIdentity P.ordinary1 ()
pointedNativeFiveNotIdentity P.ordinary2 ()
pointedNativeFiveNotIdentity P.ordinary3 ()
pointedNativeFiveNotIdentity P.ordinary4 ()
pointedNativeFiveNotIdentity P.ordinary5 ()
pointedNativeFiveNotIdentity P.ordinary6 ()
pointedNativeFiveNotIdentity P.ordinary7 ()
pointedNativeFiveNotIdentity P.ordinary8 ()
pointedNativeFiveNotIdentity P.completionJ ()

-- A single shared macro duration cannot realize all three charts.
-- At native t0 Sign skips t1 while Object advances one native step.
noCommonMacroDurationAtZero :
  roleMacroLength B.t0 R.sign ≡ roleMacroLength B.t0 R.object → ⊥
noCommonMacroDurationAtZero ()

sameAxialSiteDifferentHalf : B.orbit B.t3 ≡ B.orbit B.t9
sameAxialSiteDifferentHalf = refl

halfDistinguishedAtSameSite : macroHalf B.t3 ≡ macroHalf B.t9 → ⊥
halfDistinguishedAtSameSite ()

-- Count the actual charts present at each native phase (not product
-- cardinality guessing). Even phases: all three; odd: exactly two.
boolCount : Bool → Nat
boolCount false = 0
boolCount true = 1

activeRoleCount : B.T12 → Nat
activeRoleCount t = boolCount (roleMacroActive t R.sign) +
  (boolCount (roleMacroActive t R.object) + boolCount (roleMacroActive t R.interpretant))

expectedActiveRoleCount : B.T12 → Nat
expectedActiveRoleCount B.t0 = 3
expectedActiveRoleCount B.t1 = 2
expectedActiveRoleCount B.t2 = 3
expectedActiveRoleCount B.t3 = 2
expectedActiveRoleCount B.t4 = 3
expectedActiveRoleCount B.t5 = 2
expectedActiveRoleCount B.t6 = 3
expectedActiveRoleCount B.t7 = 2
expectedActiveRoleCount B.t8 = 3
expectedActiveRoleCount B.t9 = 2
expectedActiveRoleCount B.t10 = 3
expectedActiveRoleCount B.t11 = 2

activeRoleCountExact : ∀ t → activeRoleCount t ≡ expectedActiveRoleCount t
activeRoleCountExact B.t0 = refl
activeRoleCountExact B.t1 = refl
activeRoleCountExact B.t2 = refl
activeRoleCountExact B.t3 = refl
activeRoleCountExact B.t4 = refl
activeRoleCountExact B.t5 = refl
activeRoleCountExact B.t6 = refl
activeRoleCountExact B.t7 = refl
activeRoleCountExact B.t8 = refl
activeRoleCountExact B.t9 = refl
activeRoleCountExact B.t10 = refl
activeRoleCountExact B.t11 = refl


------------------------------------------------------------------------
-- Centre-anchored wheel: the 360-coordinate product is AMBIENT.
-- Its actual macro-boundary relation is a graph over role × pointed
-- state, not an independent product with the native phase.
-- Johl Brown / DASHI original pointed chart and native C3 geometry.
------------------------------------------------------------------------

AmbientMacroCoordinate : Set
AmbientMacroCoordinate = R.Role × (P.PointedNonary10 × B.T12)

ambientCompatibility : AmbientMacroCoordinate → Set
ambientCompatibility (r , (p , t)) = roleReopenPointed p r ≡ t

ambientEmbed : R.Role × P.PointedNonary10 → AmbientMacroCoordinate
ambientEmbed (r , p) = r , (p , roleReopenPointed p r)

ambientForget : AmbientMacroCoordinate → R.Role × P.PointedNonary10
ambientForget (r , (p , t)) = r , p

ambientEmbedCompatible : ∀ x → ambientCompatibility (ambientEmbed x)
ambientEmbedCompatible (r , p) = refl

ambientForgetEmbed : ∀ x → ambientForget (ambientEmbed x) ≡ x
ambientForgetEmbed (r , p) = refl

ambientCompatibleReconstruction : ∀ x → ambientCompatibility x →
  ambientEmbed (ambientForget x) ≡ x
ambientCompatibleReconstruction (r , (p , t)) eq =
  cong (λ u → r , (p , u)) eq

ambientUniqueNative : ∀ r p t u →
  ambientCompatibility (r , (p , t)) →
  ambientCompatibility (r , (p , u)) → t ≡ u
ambientUniqueNative r p t u a b = trans (sym a) b

ambientNativeAdmitted : ∀ r p t →
  ambientCompatibility (r , (p , t)) → roleMacroActive t r ≡ true
ambientNativeAdmitted r p t eq =
  trans (cong (λ u → roleMacroActive u r) (sym eq))
    (trans (cong nativeMacroActive (rolePhaseReadback (pointedMacroPhase p) r))
      (macroChartActive (pointedMacroChart p)))

ambientPointedReadback : ∀ r p t →
  ambientCompatibility (r , (p , t)) → rolePointedPhase t r ≡ p
ambientPointedReadback r p t eq =
  trans (cong (λ u → rolePointedPhase u r) (sym eq))
    (rolePointedReverseReadback p r)

nativeBoundaryCompatible : ∀ r t → roleMacroActive t r ≡ true →
  ambientCompatibility (r , (rolePointedPhase t r , t))
nativeBoundaryCompatible r t a = rolePointedReadback t r a

-- Count the actual graph using the already-proved native phase rank.
ambientNatEqual : Nat → Nat → Bool
ambientNatEqual zero zero = true
ambientNatEqual zero (suc b) = false
ambientNatEqual (suc a) zero = false
ambientNatEqual (suc a) (suc b) = ambientNatEqual a b

ambientNatEqualSound : ∀ a b → ambientNatEqual a b ≡ true → a ≡ b
ambientNatEqualSound zero zero _ = refl
ambientNatEqualSound zero (suc b) ()
ambientNatEqualSound (suc a) zero ()
ambientNatEqualSound (suc a) (suc b) eq =
  cong suc (ambientNatEqualSound a b eq)

ambientNatEqualRefl : ∀ a → ambientNatEqual a a ≡ true
ambientNatEqualRefl zero = refl
ambientNatEqualRefl (suc a) = ambientNatEqualRefl a

ambientAdmits : AmbientMacroCoordinate → Bool
ambientAdmits (r , (p , t)) =
  ambientNatEqual (phaseRankIndex (roleReopenPointed p r)) (phaseRankIndex t)

ambientAdmitsSound : ∀ x → ambientAdmits x ≡ true → ambientCompatibility x
ambientAdmitsSound (r , (p , t)) eq =
  phaseRankInjective (ambientNatEqualSound
    (phaseRankIndex (roleReopenPointed p r)) (phaseRankIndex t) eq)

ambientAdmitsComplete : ∀ x → ambientCompatibility x → ambientAdmits x ≡ true
ambientAdmitsComplete (r , (p , t)) eq rewrite eq =
  ambientNatEqualRefl (phaseRankIndex t)

ambientRoles : List R.Role
ambientRoles = R.sign ∷ R.object ∷ R.interpretant ∷ []

ambientPoints : List P.PointedNonary10
ambientPoints = P.ordinary0 ∷ P.ordinary1 ∷ P.ordinary2 ∷ P.ordinary3 ∷ P.ordinary4 ∷ P.ordinary5 ∷ P.ordinary6 ∷ P.ordinary7 ∷ P.ordinary8 ∷ P.completionJ ∷ []

ambientPhases : List B.T12
ambientPhases = B.t0 ∷ B.t1 ∷ B.t2 ∷ B.t3 ∷ B.t4 ∷ B.t5 ∷ B.t6 ∷ B.t7 ∷ B.t8 ∷ B.t9 ∷ B.t10 ∷ B.t11 ∷ []

ambientCountWhere : ∀ {X : Set} → (X → Nat) → List X → Nat
ambientCountWhere f [] = 0
ambientCountWhere f (x ∷ xs) = f x + ambientCountWhere f xs

ambientCandidateCount : Nat
ambientCandidateCount = ambientCountWhere (λ r →
  ambientCountWhere (λ p → ambientCountWhere (λ t → 1) ambientPhases)
    ambientPoints) ambientRoles

ambientAcceptedCount : Nat
ambientAcceptedCount = ambientCountWhere (λ r →
  ambientCountWhere (λ p →
    ambientCountWhere (λ t → boolCount (ambientAdmits (r , (p , t)))) ambientPhases)
    ambientPoints) ambientRoles

ambientCandidates360 : ambientCandidateCount ≡ 360
ambientCandidates360 = refl

ambientAccepted30 : ambientAcceptedCount ≡ 30
ambientAccepted30 = refl

-- Time weights belong to the existing native path, not semantic depth.
-- Every five macro steps use six native ticks, every ten use twelve.
pointedElapsed : Nat → P.PointedNonary10 → Nat
pointedElapsed zero p = 0
pointedElapsed (suc n) p = nativeMacroLength (pointedMacroPhase p) +
  pointedElapsed n (pointedNativeAdvance p)

pointedHalfElapsed : ∀ p → pointedElapsed 5 p ≡ 6
pointedHalfElapsed P.ordinary0 = refl
pointedHalfElapsed P.ordinary1 = refl
pointedHalfElapsed P.ordinary2 = refl
pointedHalfElapsed P.ordinary3 = refl
pointedHalfElapsed P.ordinary4 = refl
pointedHalfElapsed P.ordinary5 = refl
pointedHalfElapsed P.ordinary6 = refl
pointedHalfElapsed P.ordinary7 = refl
pointedHalfElapsed P.ordinary8 = refl
pointedHalfElapsed P.completionJ = refl

pointedFullElapsed : ∀ p → pointedElapsed 10 p ≡ 12
pointedFullElapsed P.ordinary0 = refl
pointedFullElapsed P.ordinary1 = refl
pointedFullElapsed P.ordinary2 = refl
pointedFullElapsed P.ordinary3 = refl
pointedFullElapsed P.ordinary4 = refl
pointedFullElapsed P.ordinary5 = refl
pointedFullElapsed P.ordinary6 = refl
pointedFullElapsed P.ordinary7 = refl
pointedFullElapsed P.ordinary8 = refl
pointedFullElapsed P.completionJ = refl

-- The same elapsed cost is observed in any role chart after reopening.
rolePointedElapsedOne : ∀ r p →
  roleMacroLength (roleReopenPointed p r) r ≡ pointedElapsed 1 p
rolePointedElapsedOne r p =
  trans (cong nativeMacroLength (rolePhaseReadback (pointedMacroPhase p) r))
    (sym (+-identityʳ (nativeMacroLength (pointedMacroPhase p))))


------------------------------------------------------------------------
-- Native dodecagon and retained decagon boundary coordinates.
-- These are temporal polygon charts, not spatial embeddings of the
-- antipodal origin. Johl Brown / DASHI original orbit, Möbius transport
-- and HalfChartNineRingQuotientExact. New explicit comparison only.
------------------------------------------------------------------------

nativeHexLift : Base.HexTruth → Bool → B.T12
nativeHexLift Base.hex-0 false = B.t0
nativeHexLift Base.hex-0 true = B.t1
nativeHexLift Base.hex-1 false = B.t2
nativeHexLift Base.hex-1 true = B.t3
nativeHexLift Base.hex-2 false = B.t4
nativeHexLift Base.hex-2 true = B.t5
nativeHexLift Base.hex-3 false = B.t6
nativeHexLift Base.hex-3 true = B.t7
nativeHexLift Base.hex-4 false = B.t8
nativeHexLift Base.hex-4 true = B.t9
nativeHexLift Base.hex-5 false = B.t10
nativeHexLift Base.hex-5 true = B.t11

nativeHexChart : B.T12 → Base.HexTruth × Bool
nativeHexChart B.t0 = Base.hex-0 , false
nativeHexChart B.t1 = Base.hex-0 , true
nativeHexChart B.t2 = Base.hex-1 , false
nativeHexChart B.t3 = Base.hex-1 , true
nativeHexChart B.t4 = Base.hex-2 , false
nativeHexChart B.t5 = Base.hex-2 , true
nativeHexChart B.t6 = Base.hex-3 , false
nativeHexChart B.t7 = Base.hex-3 , true
nativeHexChart B.t8 = Base.hex-4 , false
nativeHexChart B.t9 = Base.hex-4 , true
nativeHexChart B.t10 = Base.hex-5 , false
nativeHexChart B.t11 = Base.hex-5 , true

nativeHexChartReadback : ∀ h b → nativeHexChart (nativeHexLift h b) ≡ (h , b)
nativeHexChartReadback Base.hex-0 false = refl
nativeHexChartReadback Base.hex-0 true = refl
nativeHexChartReadback Base.hex-1 false = refl
nativeHexChartReadback Base.hex-1 true = refl
nativeHexChartReadback Base.hex-2 false = refl
nativeHexChartReadback Base.hex-2 true = refl
nativeHexChartReadback Base.hex-3 false = refl
nativeHexChartReadback Base.hex-3 true = refl
nativeHexChartReadback Base.hex-4 false = refl
nativeHexChartReadback Base.hex-4 true = refl
nativeHexChartReadback Base.hex-5 false = refl
nativeHexChartReadback Base.hex-5 true = refl

nativeHexLiftReadback : ∀ t →
  nativeHexLift (proj₁ (nativeHexChart t)) (proj₂ (nativeHexChart t)) ≡ t
nativeHexLiftReadback B.t0 = refl
nativeHexLiftReadback B.t1 = refl
nativeHexLiftReadback B.t2 = refl
nativeHexLiftReadback B.t3 = refl
nativeHexLiftReadback B.t4 = refl
nativeHexLiftReadback B.t5 = refl
nativeHexLiftReadback B.t6 = refl
nativeHexLiftReadback B.t7 = refl
nativeHexLiftReadback B.t8 = refl
nativeHexLiftReadback B.t9 = refl
nativeHexLiftReadback B.t10 = refl
nativeHexLiftReadback B.t11 = refl

-- The original finite Möbius +3 on HexTruth really is the native +6
-- temporal reflection under this chart, on BOTH native parity sheets.
nativeMobiusMirror : ∀ h b →
  nativeHexLift (Mobius.mobiusTransport h) b ≡ Mirror.shift6 (nativeHexLift h b)
nativeMobiusMirror Base.hex-0 false = refl
nativeMobiusMirror Base.hex-0 true = refl
nativeMobiusMirror Base.hex-1 false = refl
nativeMobiusMirror Base.hex-1 true = refl
nativeMobiusMirror Base.hex-2 false = refl
nativeMobiusMirror Base.hex-2 true = refl
nativeMobiusMirror Base.hex-3 false = refl
nativeMobiusMirror Base.hex-3 true = refl
nativeMobiusMirror Base.hex-4 false = refl
nativeMobiusMirror Base.hex-4 true = refl
nativeMobiusMirror Base.hex-5 false = refl
nativeMobiusMirror Base.hex-5 true = refl

nativeHexAdvance : Base.HexTruth → Base.HexTruth
nativeHexAdvance h = Base.fromHexIndex (Base.hex-index h + 1)

nativeHexTwoTicks : ∀ h b →
  nativeHexLift (nativeHexAdvance h) b ≡ iterate B.next 2 (nativeHexLift h b)
nativeHexTwoTicks Base.hex-0 false = refl
nativeHexTwoTicks Base.hex-0 true = refl
nativeHexTwoTicks Base.hex-1 false = refl
nativeHexTwoTicks Base.hex-1 true = refl
nativeHexTwoTicks Base.hex-2 false = refl
nativeHexTwoTicks Base.hex-2 true = refl
nativeHexTwoTicks Base.hex-3 false = refl
nativeHexTwoTicks Base.hex-3 true = refl
nativeHexTwoTicks Base.hex-4 false = refl
nativeHexTwoTicks Base.hex-4 true = refl
nativeHexTwoTicks Base.hex-5 false = refl
nativeHexTwoTicks Base.hex-5 true = refl

nativeHexRoleShift : ∀ h b →
  nativeHexLift (nativeHexAdvance (nativeHexAdvance h)) b ≡ B.shift4 (nativeHexLift h b)
nativeHexRoleShift Base.hex-0 false = refl
nativeHexRoleShift Base.hex-0 true = refl
nativeHexRoleShift Base.hex-1 false = refl
nativeHexRoleShift Base.hex-1 true = refl
nativeHexRoleShift Base.hex-2 false = refl
nativeHexRoleShift Base.hex-2 true = refl
nativeHexRoleShift Base.hex-3 false = refl
nativeHexRoleShift Base.hex-3 true = refl
nativeHexRoleShift Base.hex-4 false = refl
nativeHexRoleShift Base.hex-4 true = refl
nativeHexRoleShift Base.hex-5 false = refl
nativeHexRoleShift Base.hex-5 true = refl

nativePolygonParity : B.T12 → Bool
nativePolygonParity t = proj₂ (nativeHexChart t)

nativeMirrorPreservesParity : ∀ t →
  nativePolygonParity (Mirror.shift6 t) ≡ nativePolygonParity t
nativeMirrorPreservesParity B.t0 = refl
nativeMirrorPreservesParity B.t1 = refl
nativeMirrorPreservesParity B.t2 = refl
nativeMirrorPreservesParity B.t3 = refl
nativeMirrorPreservesParity B.t4 = refl
nativeMirrorPreservesParity B.t5 = refl
nativeMirrorPreservesParity B.t6 = refl
nativeMirrorPreservesParity B.t7 = refl
nativeMirrorPreservesParity B.t8 = refl
nativeMirrorPreservesParity B.t9 = refl
nativeMirrorPreservesParity B.t10 = refl
nativeMirrorPreservesParity B.t11 = refl

-- Reuse the ORIGINAL unfolded half-chart from the Monster arithmetic
-- donor. Its chronological seam glues the two centre visits only.
halfChartNativePhase : Half.Unfolded10 → B.T12
halfChartNativePhase Half.d0 = B.t2
halfChartNativePhase Half.d1 = B.t3
halfChartNativePhase Half.d2 = B.t4
halfChartNativePhase Half.d3 = B.t5
halfChartNativePhase Half.d4 = B.t6
halfChartNativePhase Half.r0 = B.t8
halfChartNativePhase Half.r1 = B.t9
halfChartNativePhase Half.r2 = B.t10
halfChartNativePhase Half.r3 = B.t11
halfChartNativePhase Half.r4 = B.t0

nativeHalfChart : B.T12 → Maybe Half.Unfolded10
nativeHalfChart B.t0 = just Half.r4
nativeHalfChart B.t1 = nothing
nativeHalfChart B.t2 = just Half.d0
nativeHalfChart B.t3 = just Half.d1
nativeHalfChart B.t4 = just Half.d2
nativeHalfChart B.t5 = just Half.d3
nativeHalfChart B.t6 = just Half.d4
nativeHalfChart B.t7 = nothing
nativeHalfChart B.t8 = just Half.r0
nativeHalfChart B.t9 = just Half.r1
nativeHalfChart B.t10 = just Half.r2
nativeHalfChart B.t11 = just Half.r3

halfChartNativeReadback : ∀ h → nativeHalfChart (halfChartNativePhase h) ≡ just h
halfChartNativeReadback Half.d0 = refl
halfChartNativeReadback Half.d1 = refl
halfChartNativeReadback Half.d2 = refl
halfChartNativeReadback Half.d3 = refl
halfChartNativeReadback Half.d4 = refl
halfChartNativeReadback Half.r0 = refl
halfChartNativeReadback Half.r1 = refl
halfChartNativeReadback Half.r2 = refl
halfChartNativeReadback Half.r3 = refl
halfChartNativeReadback Half.r4 = refl

halfChartNativeActive : ∀ h → nativeMacroActive (halfChartNativePhase h) ≡ true
halfChartNativeActive Half.d0 = refl
halfChartNativeActive Half.d1 = refl
halfChartNativeActive Half.d2 = refl
halfChartNativeActive Half.d3 = refl
halfChartNativeActive Half.d4 = refl
halfChartNativeActive Half.r0 = refl
halfChartNativeActive Half.r1 = refl
halfChartNativeActive Half.r2 = refl
halfChartNativeActive Half.r3 = refl
halfChartNativeActive Half.r4 = refl

nativeHalfChartReadback : ∀ t → nativeMacroActive t ≡ true →
  Σ Half.Unfolded10 (λ h → halfChartNativePhase h ≡ t)
nativeHalfChartReadback B.t0 _ = Half.r4 , refl
nativeHalfChartReadback B.t1 ()
nativeHalfChartReadback B.t2 _ = Half.d0 , refl
nativeHalfChartReadback B.t3 _ = Half.d1 , refl
nativeHalfChartReadback B.t4 _ = Half.d2 , refl
nativeHalfChartReadback B.t5 _ = Half.d3 , refl
nativeHalfChartReadback B.t6 _ = Half.d4 , refl
nativeHalfChartReadback B.t7 ()
nativeHalfChartReadback B.t8 _ = Half.r0 , refl
nativeHalfChartReadback B.t9 _ = Half.r1 , refl
nativeHalfChartReadback B.t10 _ = Half.r2 , refl
nativeHalfChartReadback B.t11 _ = Half.r3 , refl

halfChartMirror : Half.Unfolded10 → Half.Unfolded10
halfChartMirror Half.d0 = Half.r0
halfChartMirror Half.d1 = Half.r1
halfChartMirror Half.d2 = Half.r2
halfChartMirror Half.d3 = Half.r3
halfChartMirror Half.d4 = Half.r4
halfChartMirror Half.r0 = Half.d0
halfChartMirror Half.r1 = Half.d1
halfChartMirror Half.r2 = Half.d2
halfChartMirror Half.r3 = Half.d3
halfChartMirror Half.r4 = Half.d4

halfChartNativeMirror : ∀ h →
  halfChartNativePhase (halfChartMirror h) ≡ Mirror.shift6 (halfChartNativePhase h)
halfChartNativeMirror Half.d0 = refl
halfChartNativeMirror Half.d1 = refl
halfChartNativeMirror Half.d2 = refl
halfChartNativeMirror Half.d3 = refl
halfChartNativeMirror Half.d4 = refl
halfChartNativeMirror Half.r0 = refl
halfChartNativeMirror Half.r1 = refl
halfChartNativeMirror Half.r2 = refl
halfChartNativeMirror Half.r3 = refl
halfChartNativeMirror Half.r4 = refl

halfChartMacroStep : Half.Unfolded10 → Half.Unfolded10
halfChartMacroStep Half.d0 = Half.d1
halfChartMacroStep Half.d1 = Half.d2
halfChartMacroStep Half.d2 = Half.d3
halfChartMacroStep Half.d3 = Half.d4
halfChartMacroStep Half.d4 = Half.r0
halfChartMacroStep Half.r0 = Half.r1
halfChartMacroStep Half.r1 = Half.r2
halfChartMacroStep Half.r2 = Half.r3
halfChartMacroStep Half.r3 = Half.r4
halfChartMacroStep Half.r4 = Half.d0

halfChartMacroSquare : ∀ h →
  halfChartNativePhase (halfChartMacroStep h) ≡ nativeMacroStep (halfChartNativePhase h)
halfChartMacroSquare Half.d0 = refl
halfChartMacroSquare Half.d1 = refl
halfChartMacroSquare Half.d2 = refl
halfChartMacroSquare Half.d3 = refl
halfChartMacroSquare Half.d4 = refl
halfChartMacroSquare Half.r0 = refl
halfChartMacroSquare Half.r1 = refl
halfChartMacroSquare Half.r2 = refl
halfChartMacroSquare Half.r3 = refl
halfChartMacroSquare Half.r4 = refl

halfChartPointed : Half.Unfolded10 → P.PointedNonary10
halfChartPointed h = macroPointedPhase (halfChartNativePhase h)

halfChartPointedReopen : ∀ h →
  pointedMacroPhase (halfChartPointed h) ≡ halfChartNativePhase h
halfChartPointedReopen h = pointedPhaseReopens (halfChartNativePhase h) (halfChartNativeActive h)

-- A uniform concave decagon alternates tip and valley in macro ORDER.
-- This is NOT the native parity of the contracted dodecagon.
uniformMacroParity : Half.Unfolded10 → Bool
uniformMacroParity Half.d0 = false
uniformMacroParity Half.d1 = true
uniformMacroParity Half.d2 = false
uniformMacroParity Half.d3 = true
uniformMacroParity Half.d4 = false
uniformMacroParity Half.r0 = true
uniformMacroParity Half.r1 = false
uniformMacroParity Half.r2 = true
uniformMacroParity Half.r3 = false
uniformMacroParity Half.r4 = true

uniformMacroMirrorFlipsParity : ∀ h →
  uniformMacroParity (halfChartMirror h) ≡ flipColour (uniformMacroParity h)
uniformMacroMirrorFlipsParity Half.d0 = refl
uniformMacroMirrorFlipsParity Half.d1 = refl
uniformMacroMirrorFlipsParity Half.d2 = refl
uniformMacroMirrorFlipsParity Half.d3 = refl
uniformMacroMirrorFlipsParity Half.d4 = refl
uniformMacroMirrorFlipsParity Half.r0 = refl
uniformMacroMirrorFlipsParity Half.r1 = refl
uniformMacroMirrorFlipsParity Half.r2 = refl
uniformMacroMirrorFlipsParity Half.r3 = refl
uniformMacroMirrorFlipsParity Half.r4 = refl

uniformMacroParityNotNative : ∀ h →
  uniformMacroParity (halfChartMirror h) ≡ uniformMacroParity h → ⊥
uniformMacroParityNotNative Half.d0 ()
uniformMacroParityNotNative Half.d1 ()
uniformMacroParityNotNative Half.d2 ()
uniformMacroParityNotNative Half.d3 ()
uniformMacroParityNotNative Half.d4 ()
uniformMacroParityNotNative Half.r0 ()
uniformMacroParityNotNative Half.r1 ()
uniformMacroParityNotNative Half.r2 ()
uniformMacroParityNotNative Half.r3 ()
uniformMacroParityNotNative Half.r4 ()

-- The exact 10-to-9 original seam and the original 196884 arithmetic
-- remain donor facts. The boundary chart does not build a Monster action.
halfChartCentreGluing : Half.quotient Half.d0 ≡ Half.quotient Half.r0
halfChartCentreGluing = Half.baseEndpointsGlue

halfChartCentreNativeDistinct : halfChartNativePhase Half.d0 ≡ halfChartNativePhase Half.r0 → ⊥
halfChartCentreNativeDistinct ()

halfChartMonsterDimension :
  Half.unfoldedCount * MonsterFibre.finePhaseFieldCount +
  MonsterFibre.coarseSectorDimension ≡ 196884
halfChartMonsterDimension = MonsterFibre.fibreInterferenceTotalIs196884


------------------------------------------------------------------------
-- Distinguish a 54-element incidence PRODUCT from the Monster 3B
-- fixed coarse sector. Under simultaneous geometric role rotation
-- this product has no fixed basis indices, hence its permutation trace
-- is zero, not 54. No equivalence intertwining these actions follows.
------------------------------------------------------------------------

diagramRoleRotateVertex : R.Vertex → R.Vertex
diagramRoleRotateVertex (R.vertex o r) = R.vertex o (R.nextRole r)

diagramRoleRotateEdge : R.Edge → R.Edge
diagramRoleRotateEdge (R.triangleEdge o r) = R.triangleEdge o (R.nextRole r)
diagramRoleRotateEdge (R.conversePair r) = R.conversePair (R.nextRole r)

diagramRoleRotateStart : ∀ e →
  R.edgeStart (diagramRoleRotateEdge e) ≡ diagramRoleRotateVertex (R.edgeStart e)
diagramRoleRotateStart (R.triangleEdge o r) = refl
diagramRoleRotateStart (R.conversePair r) = refl

diagramRoleRotateEnd : ∀ e →
  R.edgeEnd (diagramRoleRotateEdge e) ≡ diagramRoleRotateVertex (R.edgeEnd e)
diagramRoleRotateEnd (R.triangleEdge R.forward R.sign) = refl
diagramRoleRotateEnd (R.triangleEdge R.forward R.object) = refl
diagramRoleRotateEnd (R.triangleEdge R.forward R.interpretant) = refl
diagramRoleRotateEnd (R.triangleEdge R.converse R.sign) = refl
diagramRoleRotateEnd (R.triangleEdge R.converse R.object) = refl
diagramRoleRotateEnd (R.triangleEdge R.converse R.interpretant) = refl
diagramRoleRotateEnd (R.conversePair r) = refl

diagramRoleRotateVertexCube : ∀ v →
  iterate diagramRoleRotateVertex 3 v ≡ v
diagramRoleRotateVertexCube (R.vertex R.forward R.sign) = refl
diagramRoleRotateVertexCube (R.vertex R.forward R.object) = refl
diagramRoleRotateVertexCube (R.vertex R.forward R.interpretant) = refl
diagramRoleRotateVertexCube (R.vertex R.converse R.sign) = refl
diagramRoleRotateVertexCube (R.vertex R.converse R.object) = refl
diagramRoleRotateVertexCube (R.vertex R.converse R.interpretant) = refl

diagramRoleRotateEdgeCube : ∀ e → iterate diagramRoleRotateEdge 3 e ≡ e
diagramRoleRotateEdgeCube (R.triangleEdge R.forward R.sign) = refl
diagramRoleRotateEdgeCube (R.triangleEdge R.forward R.object) = refl
diagramRoleRotateEdgeCube (R.triangleEdge R.forward R.interpretant) = refl
diagramRoleRotateEdgeCube (R.triangleEdge R.converse R.sign) = refl
diagramRoleRotateEdgeCube (R.triangleEdge R.converse R.object) = refl
diagramRoleRotateEdgeCube (R.triangleEdge R.converse R.interpretant) = refl
diagramRoleRotateEdgeCube (R.conversePair R.sign) = refl
diagramRoleRotateEdgeCube (R.conversePair R.object) = refl
diagramRoleRotateEdgeCube (R.conversePair R.interpretant) = refl

diagramVertexRotationNoFixed : ∀ v → diagramRoleRotateVertex v ≡ v → ⊥
diagramVertexRotationNoFixed (R.vertex R.forward R.sign) ()
diagramVertexRotationNoFixed (R.vertex R.forward R.object) ()
diagramVertexRotationNoFixed (R.vertex R.forward R.interpretant) ()
diagramVertexRotationNoFixed (R.vertex R.converse R.sign) ()
diagramVertexRotationNoFixed (R.vertex R.converse R.object) ()
diagramVertexRotationNoFixed (R.vertex R.converse R.interpretant) ()

DiagramVertexEdgeProduct : Set
DiagramVertexEdgeProduct = R.Vertex × R.Edge

diagramProductRotate : DiagramVertexEdgeProduct → DiagramVertexEdgeProduct
diagramProductRotate (v , e) = diagramRoleRotateVertex v , diagramRoleRotateEdge e

diagramProductRotateCube : ∀ p → iterate diagramProductRotate 3 p ≡ p
diagramProductRotateCube (v , e) =
  cong₂ _,_ (diagramRoleRotateVertexCube v) (diagramRoleRotateEdgeCube e)

diagramProductRotateNoFixed : ∀ p → diagramProductRotate p ≡ p → ⊥
diagramProductRotateNoFixed (v , e) eq =
  diagramVertexRotationNoFixed v (cong proj₁ eq)

-- In particular no injective coding into a pointwise-fixed C3 carrier
-- can intertwine the natural simultaneous role action.
diagramFixedTargetIntertwinerImpossible : ∀ {Y : Set} (encode : DiagramVertexEdgeProduct → Y) →
  (∀ {x y} → encode x ≡ encode y → x ≡ y) →
  (∀ x → encode (diagramProductRotate x) ≡ encode x) → ⊥
diagramFixedTargetIntertwinerImpossible encode injective commute =
  diagramProductRotateNoFixed (R.vertex R.forward R.sign , R.triangleEdge R.forward R.sign)
    (injective (commute (R.vertex R.forward R.sign , R.triangleEdge R.forward R.sign)))


------------------------------------------------------------------------
-- Cubical incidence weld: Johl Brown / DASHI original 27-site cube,
-- six face sheets and projective13 sign chart. New result is the
-- actual native edge correspondence and relative-role C3 quotient.
-- The fixed relative carrier is NOT an identification with Monster V2.
------------------------------------------------------------------------

freePairSheet : SSP.SSPTrit → SSP.SSPTrit → CubeFace.FaceSheet9
freePairSheet SSP.sspNegOne SSP.sspNegOne = (CubeFace.facePuncture CubeFace.negNeg)
freePairSheet SSP.sspNegOne SSP.sspZero = (CubeFace.facePuncture CubeFace.negZero)
freePairSheet SSP.sspNegOne SSP.sspPosOne = (CubeFace.facePuncture CubeFace.negPos)
freePairSheet SSP.sspZero SSP.sspNegOne = (CubeFace.facePuncture CubeFace.zeroNeg)
freePairSheet SSP.sspZero SSP.sspZero = CubeFace.faceCentre
freePairSheet SSP.sspZero SSP.sspPosOne = (CubeFace.facePuncture CubeFace.zeroPos)
freePairSheet SSP.sspPosOne SSP.sspNegOne = (CubeFace.facePuncture CubeFace.posNeg)
freePairSheet SSP.sspPosOne SSP.sspZero = (CubeFace.facePuncture CubeFace.posZero)
freePairSheet SSP.sspPosOne SSP.sspPosOne = (CubeFace.facePuncture CubeFace.posPos)

freePairSheetReadback : ∀ a b →
  CubeFace.faceSheetFreePair (freePairSheet a b) ≡ (a , b)
freePairSheetReadback SSP.sspNegOne SSP.sspNegOne = refl
freePairSheetReadback SSP.sspNegOne SSP.sspZero = refl
freePairSheetReadback SSP.sspNegOne SSP.sspPosOne = refl
freePairSheetReadback SSP.sspZero SSP.sspNegOne = refl
freePairSheetReadback SSP.sspZero SSP.sspZero = refl
freePairSheetReadback SSP.sspZero SSP.sspPosOne = refl
freePairSheetReadback SSP.sspPosOne SSP.sspNegOne = refl
freePairSheetReadback SSP.sspPosOne SSP.sspZero = refl
freePairSheetReadback SSP.sspPosOne SSP.sspPosOne = refl

sheetFreePairReadback : ∀ s →
  freePairSheet (proj₁ (CubeFace.faceSheetFreePair s))
    (proj₂ (CubeFace.faceSheetFreePair s)) ≡ s
sheetFreePairReadback (CubeFace.facePuncture CubeFace.negNeg) = refl
sheetFreePairReadback (CubeFace.facePuncture CubeFace.negZero) = refl
sheetFreePairReadback (CubeFace.facePuncture CubeFace.negPos) = refl
sheetFreePairReadback (CubeFace.facePuncture CubeFace.zeroNeg) = refl
sheetFreePairReadback CubeFace.faceCentre = refl
sheetFreePairReadback (CubeFace.facePuncture CubeFace.zeroPos) = refl
sheetFreePairReadback (CubeFace.facePuncture CubeFace.posNeg) = refl
sheetFreePairReadback (CubeFace.facePuncture CubeFace.posZero) = refl
sheetFreePairReadback (CubeFace.facePuncture CubeFace.posPos) = refl

flagOuter : CubeFace.FaceIncidence54 → Fabric.Ternary27Point
flagOuter (f , s) = CubeFace.placeOnFace f s

flagInner : CubeFace.FaceIncidence54 → Fabric.Ternary27Point
flagInner (Fabric.xNegativeFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Fabric.ternary27Point SSP.sspZero a b
flagInner (Fabric.xPositiveFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Fabric.ternary27Point SSP.sspZero a b
flagInner (Fabric.yNegativeFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Fabric.ternary27Point a SSP.sspZero b
flagInner (Fabric.yPositiveFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Fabric.ternary27Point a SSP.sspZero b
flagInner (Fabric.zNegativeFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Fabric.ternary27Point a b SSP.sspZero
flagInner (Fabric.zPositiveFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Fabric.ternary27Point a b SSP.sspZero

flagNativeEdge : ∀ f → Fabric.HypervoxelAdjacent (flagInner f) (flagOuter f)
flagNativeEdge (Fabric.xNegativeFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Fabric.adjacentX Fabric.zeroToNeg
flagNativeEdge (Fabric.xPositiveFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Fabric.adjacentX Fabric.zeroToPos
flagNativeEdge (Fabric.yNegativeFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Fabric.adjacentY Fabric.zeroToNeg
flagNativeEdge (Fabric.yPositiveFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Fabric.adjacentY Fabric.zeroToPos
flagNativeEdge (Fabric.zNegativeFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Fabric.adjacentZ Fabric.zeroToNeg
flagNativeEdge (Fabric.zPositiveFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Fabric.adjacentZ Fabric.zeroToPos

nativeEdgeFlag : ∀ {p q} → Fabric.HypervoxelAdjacent p q → CubeFace.FaceIncidence54
nativeEdgeFlag (Fabric.adjacentX {y0 = a} {z0 = b} Fabric.negToZero) = Fabric.xNegativeFace , freePairSheet a b
nativeEdgeFlag (Fabric.adjacentX {y0 = a} {z0 = b} Fabric.zeroToNeg) = Fabric.xNegativeFace , freePairSheet a b
nativeEdgeFlag (Fabric.adjacentX {y0 = a} {z0 = b} Fabric.zeroToPos) = Fabric.xPositiveFace , freePairSheet a b
nativeEdgeFlag (Fabric.adjacentX {y0 = a} {z0 = b} Fabric.posToZero) = Fabric.xPositiveFace , freePairSheet a b
nativeEdgeFlag (Fabric.adjacentY {x0 = a} {z0 = b} Fabric.negToZero) = Fabric.yNegativeFace , freePairSheet a b
nativeEdgeFlag (Fabric.adjacentY {x0 = a} {z0 = b} Fabric.zeroToNeg) = Fabric.yNegativeFace , freePairSheet a b
nativeEdgeFlag (Fabric.adjacentY {x0 = a} {z0 = b} Fabric.zeroToPos) = Fabric.yPositiveFace , freePairSheet a b
nativeEdgeFlag (Fabric.adjacentY {x0 = a} {z0 = b} Fabric.posToZero) = Fabric.yPositiveFace , freePairSheet a b
nativeEdgeFlag (Fabric.adjacentZ {x0 = a} {y0 = b} Fabric.negToZero) = Fabric.zNegativeFace , freePairSheet a b
nativeEdgeFlag (Fabric.adjacentZ {x0 = a} {y0 = b} Fabric.zeroToNeg) = Fabric.zNegativeFace , freePairSheet a b
nativeEdgeFlag (Fabric.adjacentZ {x0 = a} {y0 = b} Fabric.zeroToPos) = Fabric.zPositiveFace , freePairSheet a b
nativeEdgeFlag (Fabric.adjacentZ {x0 = a} {y0 = b} Fabric.posToZero) = Fabric.zPositiveFace , freePairSheet a b

flagEdgeRoundTrip : ∀ f → nativeEdgeFlag (flagNativeEdge f) ≡ f
flagEdgeRoundTrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagEdgeRoundTrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagEdgeRoundTrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagEdgeRoundTrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagEdgeRoundTrip (Fabric.xNegativeFace , CubeFace.faceCentre) = refl
flagEdgeRoundTrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagEdgeRoundTrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagEdgeRoundTrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagEdgeRoundTrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagEdgeRoundTrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagEdgeRoundTrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagEdgeRoundTrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagEdgeRoundTrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagEdgeRoundTrip (Fabric.xPositiveFace , CubeFace.faceCentre) = refl
flagEdgeRoundTrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagEdgeRoundTrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagEdgeRoundTrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagEdgeRoundTrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagEdgeRoundTrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagEdgeRoundTrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagEdgeRoundTrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagEdgeRoundTrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagEdgeRoundTrip (Fabric.yNegativeFace , CubeFace.faceCentre) = refl
flagEdgeRoundTrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagEdgeRoundTrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagEdgeRoundTrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagEdgeRoundTrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagEdgeRoundTrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagEdgeRoundTrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagEdgeRoundTrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagEdgeRoundTrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagEdgeRoundTrip (Fabric.yPositiveFace , CubeFace.faceCentre) = refl
flagEdgeRoundTrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagEdgeRoundTrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagEdgeRoundTrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagEdgeRoundTrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagEdgeRoundTrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagEdgeRoundTrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagEdgeRoundTrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagEdgeRoundTrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagEdgeRoundTrip (Fabric.zNegativeFace , CubeFace.faceCentre) = refl
flagEdgeRoundTrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagEdgeRoundTrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagEdgeRoundTrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagEdgeRoundTrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagEdgeRoundTrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagEdgeRoundTrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagEdgeRoundTrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagEdgeRoundTrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagEdgeRoundTrip (Fabric.zPositiveFace , CubeFace.faceCentre) = refl
flagEdgeRoundTrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagEdgeRoundTrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagEdgeRoundTrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagEdgeRoundTrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl

-- Every native oriented adjacency has the same endpoint pair as its
-- canonical zero-to-nonzero flag edge (possibly reversed).
nativeEdgeEndpoints : ∀ {p q} (e : Fabric.HypervoxelAdjacent p q) →
  ((flagInner (nativeEdgeFlag e) ≡ p) × (flagOuter (nativeEdgeFlag e) ≡ q))
  Sum.⊎ ((flagInner (nativeEdgeFlag e) ≡ q) × (flagOuter (nativeEdgeFlag e) ≡ p))
nativeEdgeEndpoints (Fabric.adjacentX {y0 = a} {z0 = b} Fabric.negToZero)
  rewrite freePairSheetReadback a b = Sum.inj₂ (refl , refl)
nativeEdgeEndpoints (Fabric.adjacentX {y0 = a} {z0 = b} Fabric.zeroToNeg)
  rewrite freePairSheetReadback a b = Sum.inj₁ (refl , refl)
nativeEdgeEndpoints (Fabric.adjacentX {y0 = a} {z0 = b} Fabric.zeroToPos)
  rewrite freePairSheetReadback a b = Sum.inj₁ (refl , refl)
nativeEdgeEndpoints (Fabric.adjacentX {y0 = a} {z0 = b} Fabric.posToZero)
  rewrite freePairSheetReadback a b = Sum.inj₂ (refl , refl)
nativeEdgeEndpoints (Fabric.adjacentY {x0 = a} {z0 = b} Fabric.negToZero)
  rewrite freePairSheetReadback a b = Sum.inj₂ (refl , refl)
nativeEdgeEndpoints (Fabric.adjacentY {x0 = a} {z0 = b} Fabric.zeroToNeg)
  rewrite freePairSheetReadback a b = Sum.inj₁ (refl , refl)
nativeEdgeEndpoints (Fabric.adjacentY {x0 = a} {z0 = b} Fabric.zeroToPos)
  rewrite freePairSheetReadback a b = Sum.inj₁ (refl , refl)
nativeEdgeEndpoints (Fabric.adjacentY {x0 = a} {z0 = b} Fabric.posToZero)
  rewrite freePairSheetReadback a b = Sum.inj₂ (refl , refl)
nativeEdgeEndpoints (Fabric.adjacentZ {x0 = a} {y0 = b} Fabric.negToZero)
  rewrite freePairSheetReadback a b = Sum.inj₂ (refl , refl)
nativeEdgeEndpoints (Fabric.adjacentZ {x0 = a} {y0 = b} Fabric.zeroToNeg)
  rewrite freePairSheetReadback a b = Sum.inj₁ (refl , refl)
nativeEdgeEndpoints (Fabric.adjacentZ {x0 = a} {y0 = b} Fabric.zeroToPos)
  rewrite freePairSheetReadback a b = Sum.inj₁ (refl , refl)
nativeEdgeEndpoints (Fabric.adjacentZ {x0 = a} {y0 = b} Fabric.posToZero)
  rewrite freePairSheetReadback a b = Sum.inj₂ (refl , refl)

swapFaceSheet : CubeFace.FaceSheet9 → CubeFace.FaceSheet9
swapFaceSheet s = freePairSheet (proj₂ (CubeFace.faceSheetFreePair s))
  (proj₁ (CubeFace.faceSheetFreePair s))

cubeRotate : Fabric.Ternary27Point → Fabric.Ternary27Point
cubeRotate (Fabric.ternary27Point x y z) = Fabric.ternary27Point z x y

flagRotate : CubeFace.FaceIncidence54 → CubeFace.FaceIncidence54
flagRotate (Fabric.xNegativeFace , s) = Fabric.yNegativeFace , swapFaceSheet s
flagRotate (Fabric.xPositiveFace , s) = Fabric.yPositiveFace , swapFaceSheet s
flagRotate (Fabric.yNegativeFace , s) = Fabric.zNegativeFace , swapFaceSheet s
flagRotate (Fabric.yPositiveFace , s) = Fabric.zPositiveFace , swapFaceSheet s
flagRotate (Fabric.zNegativeFace , s) = Fabric.xNegativeFace , s
flagRotate (Fabric.zPositiveFace , s) = Fabric.xPositiveFace , s

flagRotationCube : ∀ f → flagRotate (flagRotate (flagRotate f)) ≡ f
flagRotationCube (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagRotationCube (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagRotationCube (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagRotationCube (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagRotationCube (Fabric.xNegativeFace , CubeFace.faceCentre) = refl
flagRotationCube (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagRotationCube (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagRotationCube (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagRotationCube (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagRotationCube (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagRotationCube (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagRotationCube (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagRotationCube (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagRotationCube (Fabric.xPositiveFace , CubeFace.faceCentre) = refl
flagRotationCube (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagRotationCube (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagRotationCube (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagRotationCube (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagRotationCube (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagRotationCube (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagRotationCube (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagRotationCube (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagRotationCube (Fabric.yNegativeFace , CubeFace.faceCentre) = refl
flagRotationCube (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagRotationCube (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagRotationCube (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagRotationCube (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagRotationCube (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagRotationCube (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagRotationCube (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagRotationCube (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagRotationCube (Fabric.yPositiveFace , CubeFace.faceCentre) = refl
flagRotationCube (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagRotationCube (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagRotationCube (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagRotationCube (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagRotationCube (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagRotationCube (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagRotationCube (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagRotationCube (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagRotationCube (Fabric.zNegativeFace , CubeFace.faceCentre) = refl
flagRotationCube (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagRotationCube (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagRotationCube (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagRotationCube (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagRotationCube (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagRotationCube (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagRotationCube (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagRotationCube (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagRotationCube (Fabric.zPositiveFace , CubeFace.faceCentre) = refl
flagRotationCube (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagRotationCube (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagRotationCube (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagRotationCube (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl

flagInnerRotation : ∀ f → flagInner (flagRotate f) ≡ cubeRotate (flagInner f)
flagInnerRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagInnerRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagInnerRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagInnerRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagInnerRotation (Fabric.xNegativeFace , CubeFace.faceCentre) = refl
flagInnerRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagInnerRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagInnerRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagInnerRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagInnerRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagInnerRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagInnerRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagInnerRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagInnerRotation (Fabric.xPositiveFace , CubeFace.faceCentre) = refl
flagInnerRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagInnerRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagInnerRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagInnerRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagInnerRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagInnerRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagInnerRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagInnerRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagInnerRotation (Fabric.yNegativeFace , CubeFace.faceCentre) = refl
flagInnerRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagInnerRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagInnerRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagInnerRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagInnerRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagInnerRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagInnerRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagInnerRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagInnerRotation (Fabric.yPositiveFace , CubeFace.faceCentre) = refl
flagInnerRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagInnerRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagInnerRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagInnerRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagInnerRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagInnerRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagInnerRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagInnerRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagInnerRotation (Fabric.zNegativeFace , CubeFace.faceCentre) = refl
flagInnerRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagInnerRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagInnerRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagInnerRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagInnerRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagInnerRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagInnerRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagInnerRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagInnerRotation (Fabric.zPositiveFace , CubeFace.faceCentre) = refl
flagInnerRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagInnerRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagInnerRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagInnerRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl

flagOuterRotation : ∀ f → flagOuter (flagRotate f) ≡ cubeRotate (flagOuter f)
flagOuterRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagOuterRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagOuterRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagOuterRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagOuterRotation (Fabric.xNegativeFace , CubeFace.faceCentre) = refl
flagOuterRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagOuterRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagOuterRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagOuterRotation (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagOuterRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagOuterRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagOuterRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagOuterRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagOuterRotation (Fabric.xPositiveFace , CubeFace.faceCentre) = refl
flagOuterRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagOuterRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagOuterRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagOuterRotation (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagOuterRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagOuterRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagOuterRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagOuterRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagOuterRotation (Fabric.yNegativeFace , CubeFace.faceCentre) = refl
flagOuterRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagOuterRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagOuterRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagOuterRotation (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagOuterRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagOuterRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagOuterRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagOuterRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagOuterRotation (Fabric.yPositiveFace , CubeFace.faceCentre) = refl
flagOuterRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagOuterRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagOuterRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagOuterRotation (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagOuterRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagOuterRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagOuterRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagOuterRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagOuterRotation (Fabric.zNegativeFace , CubeFace.faceCentre) = refl
flagOuterRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagOuterRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagOuterRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagOuterRotation (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagOuterRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagOuterRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagOuterRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagOuterRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagOuterRotation (Fabric.zPositiveFace , CubeFace.faceCentre) = refl
flagOuterRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagOuterRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagOuterRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagOuterRotation (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl

flagRotationNoFixed : ∀ f → flagRotate f ≡ f → ⊥
flagRotationNoFixed (Fabric.xNegativeFace , s) ()
flagRotationNoFixed (Fabric.xPositiveFace , s) ()
flagRotationNoFixed (Fabric.yNegativeFace , s) ()
flagRotationNoFixed (Fabric.yPositiveFace , s) ()
flagRotationNoFixed (Fabric.zNegativeFace , s) ()
flagRotationNoFixed (Fabric.zPositiveFace , s) ()

-- A co-moving role frame is additional retained data, not an equality
-- between the raw face flag action and a fixed Monster sector.
roleFrame : R.Role → CubeFace.FaceIncidence54 → CubeFace.FaceIncidence54
roleFrame R.sign f = f
roleFrame R.object f = flagRotate f
roleFrame R.interpretant f = flagRotate (flagRotate f)

roleUnframe : R.Role → CubeFace.FaceIncidence54 → CubeFace.FaceIncidence54
roleUnframe R.sign f = f
roleUnframe R.object f = flagRotate (flagRotate f)
roleUnframe R.interpretant f = flagRotate f

relativeFlagInvariant : ∀ r f →
  roleUnframe (R.nextRole r) (flagRotate f) ≡ roleUnframe r f
relativeFlagInvariant R.sign f = flagRotationCube f
relativeFlagInvariant R.object f = refl
relativeFlagInvariant R.interpretant f = refl

relativeFlagReopen : ∀ r f → roleFrame r (roleUnframe r f) ≡ f
relativeFlagReopen R.sign f = refl
relativeFlagReopen R.object f = flagRotationCube f
relativeFlagReopen R.interpretant f = flagRotationCube f

relativeFlagClose : ∀ r f → roleUnframe r (roleFrame r f) ≡ f
relativeFlagClose R.sign f = refl
relativeFlagClose R.object f = flagRotationCube f
relativeFlagClose R.interpretant f = flagRotationCube f

relativeFlagCanonical : ∀ r f → Σ CubeFace.FaceIncidence54
  (λ g → roleFrame r g ≡ f)
relativeFlagCanonical r f = roleUnframe r f , relativeFlagReopen r f

-- Existing cube strata and face-incidence counts, no new enumeration.
cubeCoreShell : Fabric.hypervoxelStateCount ≡
  Strata.centreCount + Strata.cornerCount + (Strata.edgeCentreCount + Strata.faceCentreCount)
cubeCoreShell = refl

cubeIntermediateShell18 : Strata.edgeCentreCount + Strata.faceCentreCount ≡ 18
cubeIntermediateShell18 = refl

cubeFaceFlag54 : CubeFace.faceIncidenceCount ≡ 54
cubeFaceFlag54 = refl

-- Pascal recurrence for coefficients of (2+x)^n: fixed signed
-- coordinate contributes two choices; free coordinate contributes one.
-- Zero-count is face dimension, NOT finite-field incidence.
cubicalFaceCount : Nat → Nat → Nat
cubicalFaceCount zero zero = 1
cubicalFaceCount zero (suc k) = 0
cubicalFaceCount (suc n) zero = 2 * cubicalFaceCount n zero
cubicalFaceCount (suc n) (suc k) =
  2 * cubicalFaceCount n (suc k) + cubicalFaceCount n k

cubeFacePolynomial : List Nat
cubeFacePolynomial = cubicalFaceCount 3 0 ∷ cubicalFaceCount 3 1 ∷
  cubicalFaceCount 3 2 ∷ cubicalFaceCount 3 3 ∷ []

cubeFacePolynomialExact : cubeFacePolynomial ≡ 8 ∷ 12 ∷ 6 ∷ 1 ∷ []
cubeFacePolynomialExact = refl

penteractFacePolynomial : List Nat
penteractFacePolynomial = cubicalFaceCount 5 0 ∷ cubicalFaceCount 5 1 ∷
  cubicalFaceCount 5 2 ∷ cubicalFaceCount 5 3 ∷ cubicalFaceCount 5 4 ∷
  cubicalFaceCount 5 5 ∷ []

penteractFacePolynomialExact : penteractFacePolynomial ≡ 32 ∷ 80 ∷ 80 ∷ 40 ∷ 10 ∷ 1 ∷ []
penteractFacePolynomialExact = refl


-- Arbitrary-rank cubical faces: the very same original Depth.Word is
-- reconstructed from the dimension-indexed face constructors.
data CubicalFace : Nat → Nat → Set where
  emptyCoordinateFace : CubicalFace 0 0
  lowerFixed : ∀ {n k} → CubicalFace n k → CubicalFace (suc n) k
  upperFixed : ∀ {n k} → CubicalFace n k → CubicalFace (suc n) k
  freeCoordinate : ∀ {n k} → CubicalFace n k → CubicalFace (suc n) (suc k)

AnyCubicalFace : Nat → Set
AnyCubicalFace n = Σ Nat (CubicalFace n)

prependCubical : ∀ {n} → SSP.SSPTrit → AnyCubicalFace n → AnyCubicalFace (suc n)
prependCubical SSP.sspNegOne (k , f) = k , lowerFixed f
prependCubical SSP.sspPosOne (k , f) = k , upperFixed f
prependCubical SSP.sspZero (k , f) = suc k , freeCoordinate f

wordCubicalFace : ∀ {n} → Depth.Word n → AnyCubicalFace n
wordCubicalFace Vec.[] = 0 , emptyCoordinateFace
wordCubicalFace (x Vec.∷ xs) = prependCubical x (wordCubicalFace xs)

faceToWord : ∀ {n k} → CubicalFace n k → Depth.Word n
faceToWord emptyCoordinateFace = Vec.[]
faceToWord (lowerFixed f) = SSP.sspNegOne Vec.∷ faceToWord f
faceToWord (upperFixed f) = SSP.sspPosOne Vec.∷ faceToWord f
faceToWord (freeCoordinate f) = SSP.sspZero Vec.∷ faceToWord f

unpackCubicalFace : ∀ {n} → AnyCubicalFace n → Depth.Word n
unpackCubicalFace (k , f) = faceToWord f

prependCubicalWord : ∀ {n} x (f : AnyCubicalFace n) →
  unpackCubicalFace (prependCubical x f) ≡ x Vec.∷ unpackCubicalFace f
prependCubicalWord SSP.sspNegOne (k , f) = refl
prependCubicalWord SSP.sspPosOne (k , f) = refl
prependCubicalWord SSP.sspZero (k , f) = refl

cubicalWordReadback : ∀ {n} (w : Depth.Word n) →
  unpackCubicalFace (wordCubicalFace w) ≡ w
cubicalWordReadback Vec.[] = refl
cubicalWordReadback (x Vec.∷ xs) =
  trans (prependCubicalWord x (wordCubicalFace xs))
    (cong (λ ys → x Vec.∷ ys) (cubicalWordReadback xs))

cubicalFaceReadback : ∀ {n k} (f : CubicalFace n k) →
  wordCubicalFace (faceToWord f) ≡ (k , f)
cubicalFaceReadback emptyCoordinateFace = refl
cubicalFaceReadback (lowerFixed f) =
  cong (prependCubical SSP.sspNegOne) (cubicalFaceReadback f)
cubicalFaceReadback (upperFixed f) =
  cong (prependCubical SSP.sspPosOne) (cubicalFaceReadback f)
cubicalFaceReadback (freeCoordinate f) =
  cong (prependCubical SSP.sspZero) (cubicalFaceReadback f)

cubicalDimension : ∀ {n} → Depth.Word n → Nat
cubicalDimension w = proj₁ (wordCubicalFace w)

-- Native antipode preserves every cubical face dimension.
prependDimensionAntipode : ∀ {n} (t : SSP.SSPTrit) (x y : AnyCubicalFace n) →
  proj₁ x ≡ proj₁ y →
  proj₁ (prependCubical (Antipode.strictAntipode t) x) ≡
  proj₁ (prependCubical t y)
prependDimensionAntipode SSP.sspNegOne (k , f) (j , g) eq = eq
prependDimensionAntipode SSP.sspPosOne (k , f) (j , g) eq = eq
prependDimensionAntipode SSP.sspZero (k , f) (j , g) eq = cong suc eq

cubicalDimensionAntipode : ∀ {n} (w : Depth.Word n) →
  cubicalDimension (Depth.negateWord w) ≡ cubicalDimension w
cubicalDimensionAntipode Vec.[] = refl
cubicalDimensionAntipode (x Vec.∷ xs) =
  prependDimensionAntipode x (wordCubicalFace (Depth.negateWord xs))
    (wordCubicalFace xs) (cubicalDimensionAntipode xs)

-- Same underlying rank-three axes already owned by the original signed
-- projective chart; the geometric and finite-field incidences differ.
cubeProjectiveSupportCounts : 13 ≡ 3 + 6 + 4
cubeProjectiveSupportCounts = CubeProjective.exactThirteenBySupport


-- The relative coordinate distinguishes EXACTLY the simultaneous
-- role/flag orbits: equality is equivalent to reopening in the other
-- role. The raw C3 action remains free; the diagonal quotient is fixed.
relativeFlagFibreForward : ∀ r s f g →
  roleUnframe r f ≡ roleUnframe s g →
  roleFrame s (roleUnframe r f) ≡ g
relativeFlagFibreForward r s f g eq =
  trans (cong (roleFrame s) eq) (relativeFlagReopen s g)

relativeFlagFibreBackward : ∀ r s f g →
  roleFrame s (roleUnframe r f) ≡ g →
  roleUnframe r f ≡ roleUnframe s g
relativeFlagFibreBackward r s f g eq =
  trans (sym (relativeFlagClose s (roleUnframe r f)))
    (cong (roleUnframe s) eq)

-- Gaussian subspace count recurrence (RREF pivot split); rank-five
-- concrete values. This is a count calculator, not a general typed
-- enumeration of every finite-field subspace.
cubicalPow3 : Nat → Nat
cubicalPow3 zero = 1
cubicalPow3 (suc n) = 3 * cubicalPow3 n

projectiveSubspaceCount : Nat → Nat → Nat
projectiveSubspaceCount zero zero = 1
projectiveSubspaceCount zero (suc k) = 0
projectiveSubspaceCount (suc n) zero = 1
projectiveSubspaceCount (suc n) (suc k) =
  projectiveSubspaceCount n (suc k) +
  cubicalPow3 (n ∸ k) * projectiveSubspaceCount n k

rankFiveProjectiveCounts : List Nat
rankFiveProjectiveCounts = projectiveSubspaceCount 5 1 ∷
  projectiveSubspaceCount 5 2 ∷ projectiveSubspaceCount 5 3 ∷
  projectiveSubspaceCount 5 4 ∷ projectiveSubspaceCount 5 5 ∷ []

rankFiveProjectiveCountsExact :
  rankFiveProjectiveCounts ≡ 121 ∷ 1210 ∷ 1210 ∷ 121 ∷ 1 ∷ []
rankFiveProjectiveCountsExact = refl

-- Explicit oriented native four-cycle across the core/shell boundary.
-- Four adjacent moves use original HypervoxelAdjacent constructors;
-- each endpoint is shared, so an oriented unit circulation balances.
cubeFlowX : Fabric.Ternary27Point
cubeFlowX = Fabric.ternary27Point SSP.sspPosOne SSP.sspZero SSP.sspZero

cubeFlowY : Fabric.Ternary27Point
cubeFlowY = Fabric.ternary27Point SSP.sspZero SSP.sspPosOne SSP.sspZero

cubeFlowXY : Fabric.Ternary27Point
cubeFlowXY = Fabric.ternary27Point SSP.sspPosOne SSP.sspPosOne SSP.sspZero

cubeFlowFirst : Fabric.HypervoxelAdjacent Fabric.origin cubeFlowX
cubeFlowFirst = Fabric.adjacentX Fabric.zeroToPos

cubeFlowSecond : Fabric.HypervoxelAdjacent cubeFlowX cubeFlowXY
cubeFlowSecond = Fabric.adjacentY Fabric.zeroToPos

cubeFlowThird : Fabric.HypervoxelAdjacent cubeFlowXY cubeFlowY
cubeFlowThird = Fabric.adjacentX Fabric.posToZero

cubeFlowFourth : Fabric.HypervoxelAdjacent cubeFlowY Fabric.origin
cubeFlowFourth = Fabric.adjacentY Fabric.posToZero


------------------------------------------------------------------------
-- Stage atlas / p13 exponent chart. Original stage and p13 owners
-- retain their separate semantic identity observations. This is a
-- coordinate intertwiner, not a guarded transition automorphism.
------------------------------------------------------------------------

nativeAtlas : B.T12 → Atlas12.StageAtlasZeroToEleven
nativeAtlas B.t0 = Atlas12.atlas-0
nativeAtlas B.t1 = Atlas12.atlas-1
nativeAtlas B.t2 = Atlas12.atlas-2
nativeAtlas B.t3 = Atlas12.atlas-3
nativeAtlas B.t4 = Atlas12.atlas-4
nativeAtlas B.t5 = Atlas12.atlas-5
nativeAtlas B.t6 = Atlas12.atlas-6
nativeAtlas B.t7 = Atlas12.atlas-7
nativeAtlas B.t8 = Atlas12.atlas-8
nativeAtlas B.t9 = Atlas12.atlas-9
nativeAtlas B.t10 = Atlas12.atlas-10
nativeAtlas B.t11 = Atlas12.atlas-11

atlasNative : Atlas12.StageAtlasZeroToEleven → B.T12
atlasNative Atlas12.atlas-0 = B.t0
atlasNative Atlas12.atlas-1 = B.t1
atlasNative Atlas12.atlas-2 = B.t2
atlasNative Atlas12.atlas-3 = B.t3
atlasNative Atlas12.atlas-4 = B.t4
atlasNative Atlas12.atlas-5 = B.t5
atlasNative Atlas12.atlas-6 = B.t6
atlasNative Atlas12.atlas-7 = B.t7
atlasNative Atlas12.atlas-8 = B.t8
atlasNative Atlas12.atlas-9 = B.t9
atlasNative Atlas12.atlas-10 = B.t10
atlasNative Atlas12.atlas-11 = B.t11

nativeAtlasReopen : ∀ t → atlasNative (nativeAtlas t) ≡ t
nativeAtlasReopen B.t0 = refl
nativeAtlasReopen B.t1 = refl
nativeAtlasReopen B.t2 = refl
nativeAtlasReopen B.t3 = refl
nativeAtlasReopen B.t4 = refl
nativeAtlasReopen B.t5 = refl
nativeAtlasReopen B.t6 = refl
nativeAtlasReopen B.t7 = refl
nativeAtlasReopen B.t8 = refl
nativeAtlasReopen B.t9 = refl
nativeAtlasReopen B.t10 = refl
nativeAtlasReopen B.t11 = refl

atlasNativeReopen : ∀ a → nativeAtlas (atlasNative a) ≡ a
atlasNativeReopen Atlas12.atlas-0 = refl
atlasNativeReopen Atlas12.atlas-1 = refl
atlasNativeReopen Atlas12.atlas-2 = refl
atlasNativeReopen Atlas12.atlas-3 = refl
atlasNativeReopen Atlas12.atlas-4 = refl
atlasNativeReopen Atlas12.atlas-5 = refl
atlasNativeReopen Atlas12.atlas-6 = refl
atlasNativeReopen Atlas12.atlas-7 = refl
atlasNativeReopen Atlas12.atlas-8 = refl
atlasNativeReopen Atlas12.atlas-9 = refl
atlasNativeReopen Atlas12.atlas-10 = refl
atlasNativeReopen Atlas12.atlas-11 = refl

nativeAtlasIndex : ∀ t → Atlas12.toNat (nativeAtlas t) ≡ phaseRankIndex t
nativeAtlasIndex B.t0 = refl
nativeAtlasIndex B.t1 = refl
nativeAtlasIndex B.t2 = refl
nativeAtlasIndex B.t3 = refl
nativeAtlasIndex B.t4 = refl
nativeAtlasIndex B.t5 = refl
nativeAtlasIndex B.t6 = refl
nativeAtlasIndex B.t7 = refl
nativeAtlasIndex B.t8 = refl
nativeAtlasIndex B.t9 = refl
nativeAtlasIndex B.t10 = refl
nativeAtlasIndex B.t11 = refl

nativeP13Exponent : B.T12 → P13.P13UnitClass
nativeP13Exponent B.t0 = P13.p13-unit0
nativeP13Exponent B.t1 = P13.p13-unit1
nativeP13Exponent B.t2 = P13.p13-unit2
nativeP13Exponent B.t3 = P13.p13-unit3
nativeP13Exponent B.t4 = P13.p13-unit4
nativeP13Exponent B.t5 = P13.p13-unit5
nativeP13Exponent B.t6 = P13.p13-unit6
nativeP13Exponent B.t7 = P13.p13-unit7
nativeP13Exponent B.t8 = P13.p13-unit8
nativeP13Exponent B.t9 = P13.p13-unit9
nativeP13Exponent B.t10 = P13.p13-unit10
nativeP13Exponent B.t11 = P13.p13-unit11

p13ExponentNative : P13.P13UnitClass → B.T12
p13ExponentNative P13.p13-unit0 = B.t0
p13ExponentNative P13.p13-unit1 = B.t1
p13ExponentNative P13.p13-unit2 = B.t2
p13ExponentNative P13.p13-unit3 = B.t3
p13ExponentNative P13.p13-unit4 = B.t4
p13ExponentNative P13.p13-unit5 = B.t5
p13ExponentNative P13.p13-unit6 = B.t6
p13ExponentNative P13.p13-unit7 = B.t7
p13ExponentNative P13.p13-unit8 = B.t8
p13ExponentNative P13.p13-unit9 = B.t9
p13ExponentNative P13.p13-unit10 = B.t10
p13ExponentNative P13.p13-unit11 = B.t11

nativeP13Reopen : ∀ t → p13ExponentNative (nativeP13Exponent t) ≡ t
nativeP13Reopen B.t0 = refl
nativeP13Reopen B.t1 = refl
nativeP13Reopen B.t2 = refl
nativeP13Reopen B.t3 = refl
nativeP13Reopen B.t4 = refl
nativeP13Reopen B.t5 = refl
nativeP13Reopen B.t6 = refl
nativeP13Reopen B.t7 = refl
nativeP13Reopen B.t8 = refl
nativeP13Reopen B.t9 = refl
nativeP13Reopen B.t10 = refl
nativeP13Reopen B.t11 = refl

p13NativeReopen : ∀ u → nativeP13Exponent (p13ExponentNative u) ≡ u
p13NativeReopen P13.p13-unit0 = refl
p13NativeReopen P13.p13-unit1 = refl
p13NativeReopen P13.p13-unit2 = refl
p13NativeReopen P13.p13-unit3 = refl
p13NativeReopen P13.p13-unit4 = refl
p13NativeReopen P13.p13-unit5 = refl
p13NativeReopen P13.p13-unit6 = refl
p13NativeReopen P13.p13-unit7 = refl
p13NativeReopen P13.p13-unit8 = refl
p13NativeReopen P13.p13-unit9 = refl
p13NativeReopen P13.p13-unit10 = refl
p13NativeReopen P13.p13-unit11 = refl

nativeP13Step : ∀ t → nativeP13Exponent (B.next t) ≡ P13.succP13UnitClass (nativeP13Exponent t)
nativeP13Step B.t0 = refl
nativeP13Step B.t1 = refl
nativeP13Step B.t2 = refl
nativeP13Step B.t3 = refl
nativeP13Step B.t4 = refl
nativeP13Step B.t5 = refl
nativeP13Step B.t6 = refl
nativeP13Step B.t7 = refl
nativeP13Step B.t8 = refl
nativeP13Step B.t9 = refl
nativeP13Step B.t10 = refl
nativeP13Step B.t11 = refl

nativeP13Third : ∀ t → nativeP13Exponent (B.shift4 t) ≡
  P13.composeP13UnitClass P13.p13UnitThirdTurnElement (nativeP13Exponent t)
nativeP13Third B.t0 = refl
nativeP13Third B.t1 = refl
nativeP13Third B.t2 = refl
nativeP13Third B.t3 = refl
nativeP13Third B.t4 = refl
nativeP13Third B.t5 = refl
nativeP13Third B.t6 = refl
nativeP13Third B.t7 = refl
nativeP13Third B.t8 = refl
nativeP13Third B.t9 = refl
nativeP13Third B.t10 = refl
nativeP13Third B.t11 = refl

nativeP13Half : ∀ t → nativeP13Exponent (Mirror.shift6 t) ≡
  P13.composeP13UnitClass P13.p13UnitHalfTurnElement (nativeP13Exponent t)
nativeP13Half B.t0 = refl
nativeP13Half B.t1 = refl
nativeP13Half B.t2 = refl
nativeP13Half B.t3 = refl
nativeP13Half B.t4 = refl
nativeP13Half B.t5 = refl
nativeP13Half B.t6 = refl
nativeP13Half B.t7 = refl
nativeP13Half B.t8 = refl
nativeP13Half B.t9 = refl
nativeP13Half B.t10 = refl
nativeP13Half B.t11 = refl

atlasRoleShift : Atlas12.StageAtlasZeroToEleven → Atlas12.StageAtlasZeroToEleven
atlasRoleShift a = nativeAtlas (B.shift4 (atlasNative a))

atlasMirrorShift : Atlas12.StageAtlasZeroToEleven → Atlas12.StageAtlasZeroToEleven
atlasMirrorShift a = nativeAtlas (Mirror.shift6 (atlasNative a))

atlasRolePreservesResidue : ∀ a → Atlas12.residue-of (atlasRoleShift a) ≡ Atlas12.residue-of a
atlasRolePreservesResidue Atlas12.atlas-0 = refl
atlasRolePreservesResidue Atlas12.atlas-1 = refl
atlasRolePreservesResidue Atlas12.atlas-2 = refl
atlasRolePreservesResidue Atlas12.atlas-3 = refl
atlasRolePreservesResidue Atlas12.atlas-4 = refl
atlasRolePreservesResidue Atlas12.atlas-5 = refl
atlasRolePreservesResidue Atlas12.atlas-6 = refl
atlasRolePreservesResidue Atlas12.atlas-7 = refl
atlasRolePreservesResidue Atlas12.atlas-8 = refl
atlasRolePreservesResidue Atlas12.atlas-9 = refl
atlasRolePreservesResidue Atlas12.atlas-10 = refl
atlasRolePreservesResidue Atlas12.atlas-11 = refl

atlasHexMirror : ∀ h b → nativeAtlas (nativeHexLift (Mobius.mobiusTransport h) b) ≡
  atlasMirrorShift (nativeAtlas (nativeHexLift h b))
atlasHexMirror h b =
  trans (cong nativeAtlas (nativeMobiusMirror h b))
    (cong (λ t → nativeAtlas (Mirror.shift6 t)) (sym (nativeAtlasReopen (nativeHexLift h b))))

-- The existing p13 identity observation is stage 1, not the exponent
-- index zero. An anchored rechart is an explicit change of coordinates.
p13IdentityAnchoredAtlas : P13.P13UnitClass → Atlas12.StageAtlasZeroToEleven
p13IdentityAnchoredAtlas u = nativeAtlas (B.next (p13ExponentNative u))

p13AnchorMatchesOriginal : p13IdentityAnchoredAtlas P13.p13UnitIdentity ≡
  Adapter.stageIdentityPoint Adapter.canonicalP13PrimeLaneStage12ActionAdapter
p13AnchorMatchesOriginal = refl

-- No guarded edge leaves atlas-11 within the 0..11 chart. The separate
-- 0..12 owner has a guarded extension, not a cyclic reset.
atlasElevenSink : ∀ {a} → Guard.GuardedStageEdge Atlas12.atlas-11 a → ⊥
atlasElevenSink ()

atlasSevenNineNotDirect : Guard.GuardedStageEdge Atlas12.atlas-7 Atlas12.atlas-9 → ⊥
atlasSevenNineNotDirect ()

atlasRoleNotGuardAutomorphism :
  (∀ {a b} → Guard.GuardedStageEdge a b →
    Guard.GuardedStageEdge (atlasRoleShift a) (atlasRoleShift b)) → ⊥
atlasRoleNotGuardAutomorphism lift = atlasElevenSink (lift Guard.isolateResidual)

atlasMirrorNotGuardAutomorphism :
  (∀ {a b} → Guard.GuardedStageEdge a b →
    Guard.GuardedStageEdge (atlasMirrorShift a) (atlasMirrorShift b)) → ⊥
atlasMirrorNotGuardAutomorphism lift = atlasElevenSink (lift Guard.branchAfterDecision)

-- The omitted macro positions are omitted only by native boundary
-- projection, not by the atlas's original admission topology.
atlasOneNativeIntermediate : nativeMacroActive (atlasNative Atlas12.atlas-1) ≡ false
atlasOneNativeIntermediate = refl

atlasSevenNativeIntermediate : nativeMacroActive (atlasNative Atlas12.atlas-7) ≡ false
atlasSevenNativeIntermediate = refl


------------------------------------------------------------------------
-- [111] axial projection of the ORIGINAL 27-address cube. Offset
-- integer differences (not F3 differences) retain the 19 planar keys.
-- The new chart is a display/coordinate weld, not a braid isotopy.
------------------------------------------------------------------------

projectionTritRank : SSP.SSPTrit → Nat
projectionTritRank SSP.sspNegOne = 0
projectionTritRank SSP.sspZero = 1
projectionTritRank SSP.sspPosOne = 2

cubeProjectionDifference : SSP.SSPTrit → SSP.SSPTrit → Nat
cubeProjectionDifference a b = (projectionTritRank a + 2) ∸ projectionTritRank b

CubeProjectionKey : Set
CubeProjectionKey = Nat × Nat

cubeDiagonalProjection : Fabric.Ternary27Point → CubeProjectionKey
cubeDiagonalProjection (Fabric.ternary27Point x y z) =
  cubeProjectionDifference x z , cubeProjectionDifference y z

cubeProjectionKeyEqual : CubeProjectionKey → CubeProjectionKey → Bool
cubeProjectionKeyEqual (a , b) (c , d) with ambientNatEqual a c
... | false = false
... | true = ambientNatEqual b d

cubeProjectionPoints : List Fabric.Ternary27Point
cubeProjectionPoints = (Fabric.ternary27Point SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne) ∷ (Fabric.ternary27Point SSP.sspNegOne SSP.sspNegOne SSP.sspZero) ∷ (Fabric.ternary27Point SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne) ∷ (Fabric.ternary27Point SSP.sspNegOne SSP.sspZero SSP.sspNegOne) ∷ (Fabric.ternary27Point SSP.sspNegOne SSP.sspZero SSP.sspZero) ∷ (Fabric.ternary27Point SSP.sspNegOne SSP.sspZero SSP.sspPosOne) ∷ (Fabric.ternary27Point SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne) ∷ (Fabric.ternary27Point SSP.sspNegOne SSP.sspPosOne SSP.sspZero) ∷ (Fabric.ternary27Point SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne) ∷ (Fabric.ternary27Point SSP.sspZero SSP.sspNegOne SSP.sspNegOne) ∷ (Fabric.ternary27Point SSP.sspZero SSP.sspNegOne SSP.sspZero) ∷ (Fabric.ternary27Point SSP.sspZero SSP.sspNegOne SSP.sspPosOne) ∷ (Fabric.ternary27Point SSP.sspZero SSP.sspZero SSP.sspNegOne) ∷ (Fabric.ternary27Point SSP.sspZero SSP.sspZero SSP.sspZero) ∷ (Fabric.ternary27Point SSP.sspZero SSP.sspZero SSP.sspPosOne) ∷ (Fabric.ternary27Point SSP.sspZero SSP.sspPosOne SSP.sspNegOne) ∷ (Fabric.ternary27Point SSP.sspZero SSP.sspPosOne SSP.sspZero) ∷ (Fabric.ternary27Point SSP.sspZero SSP.sspPosOne SSP.sspPosOne) ∷ (Fabric.ternary27Point SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne) ∷ (Fabric.ternary27Point SSP.sspPosOne SSP.sspNegOne SSP.sspZero) ∷ (Fabric.ternary27Point SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne) ∷ (Fabric.ternary27Point SSP.sspPosOne SSP.sspZero SSP.sspNegOne) ∷ (Fabric.ternary27Point SSP.sspPosOne SSP.sspZero SSP.sspZero) ∷ (Fabric.ternary27Point SSP.sspPosOne SSP.sspZero SSP.sspPosOne) ∷ (Fabric.ternary27Point SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne) ∷ (Fabric.ternary27Point SSP.sspPosOne SSP.sspPosOne SSP.sspZero) ∷ (Fabric.ternary27Point SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne) ∷ []

cubeProjectionKeys : List CubeProjectionKey
cubeProjectionKeys = (0 , 0) ∷ (0 , 1) ∷ (0 , 2) ∷ (0 , 3) ∷ (0 , 4) ∷ (1 , 0) ∷ (1 , 1) ∷ (1 , 2) ∷ (1 , 3) ∷ (1 , 4) ∷ (2 , 0) ∷ (2 , 1) ∷ (2 , 2) ∷ (2 , 3) ∷ (2 , 4) ∷ (3 , 0) ∷ (3 , 1) ∷ (3 , 2) ∷ (3 , 3) ∷ (3 , 4) ∷ (4 , 0) ∷ (4 , 1) ∷ (4 , 2) ∷ (4 , 3) ∷ (4 , 4) ∷ []

cubeProjectionFibreSize : CubeProjectionKey → Nat
cubeProjectionFibreSize k = ambientCountWhere
  (λ p → boolCount (cubeProjectionKeyEqual k (cubeDiagonalProjection p))) cubeProjectionPoints

cubeProjectionMultiplicity : Nat → Nat
cubeProjectionMultiplicity n = ambientCountWhere
  (λ k → boolCount (ambientNatEqual n (cubeProjectionFibreSize k))) cubeProjectionKeys

cubeProjectionTwelveSingle : cubeProjectionMultiplicity 1 ≡ 12
cubeProjectionTwelveSingle = refl

cubeProjectionSixDouble : cubeProjectionMultiplicity 2 ≡ 6
cubeProjectionSixDouble = refl

cubeProjectionOneTriple : cubeProjectionMultiplicity 3 ≡ 1
cubeProjectionOneTriple = refl

cubeProjectionSixEmpty : cubeProjectionMultiplicity 0 ≡ 6
cubeProjectionSixEmpty = refl

cubeProjectionCentralFibre : cubeProjectionFibreSize (2 , 2) ≡ 3
cubeProjectionCentralFibre = refl

cubeProjectionMass : ambientCountWhere cubeProjectionFibreSize cubeProjectionKeys ≡ 27
cubeProjectionMass = refl

------------------------------------------------------------------------
-- Reuse original Zeta54Site (also Shem's 54->53 quotient input).
-- A relative face flag can be read as sheet sign, selected coordinate
-- index (a trit) and the two free trits. This chart does not equate
-- phase exchange, global antipode, and the diagonal C3 action.
------------------------------------------------------------------------

flagToZetaSite : CubeFace.FaceIncidence54 → Zeta54.Zeta54Site
flagToZetaSite (Fabric.xNegativeFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Zeta54.zeta54Site Zeta54.inverseZetaSheet
  (Fabric.ternary27Point SSP.sspNegOne a b)
flagToZetaSite (Fabric.xPositiveFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Zeta54.zeta54Site Zeta54.zetaSheet
  (Fabric.ternary27Point SSP.sspNegOne a b)
flagToZetaSite (Fabric.yNegativeFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Zeta54.zeta54Site Zeta54.inverseZetaSheet
  (Fabric.ternary27Point SSP.sspZero a b)
flagToZetaSite (Fabric.yPositiveFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Zeta54.zeta54Site Zeta54.zetaSheet
  (Fabric.ternary27Point SSP.sspZero a b)
flagToZetaSite (Fabric.zNegativeFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Zeta54.zeta54Site Zeta54.inverseZetaSheet
  (Fabric.ternary27Point SSP.sspPosOne a b)
flagToZetaSite (Fabric.zPositiveFace , s) with CubeFace.faceSheetFreePair s
... | a , b = Zeta54.zeta54Site Zeta54.zetaSheet
  (Fabric.ternary27Point SSP.sspPosOne a b)

zetaSiteToFlag : Zeta54.Zeta54Site → CubeFace.FaceIncidence54
zetaSiteToFlag (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspNegOne a b)) =
  Fabric.xNegativeFace , freePairSheet a b
zetaSiteToFlag (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspNegOne a b)) =
  Fabric.xPositiveFace , freePairSheet a b
zetaSiteToFlag (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspZero a b)) =
  Fabric.yNegativeFace , freePairSheet a b
zetaSiteToFlag (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspZero a b)) =
  Fabric.yPositiveFace , freePairSheet a b
zetaSiteToFlag (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspPosOne a b)) =
  Fabric.zNegativeFace , freePairSheet a b
zetaSiteToFlag (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspPosOne a b)) =
  Fabric.zPositiveFace , freePairSheet a b

flagZetaRoundtrip : ∀ f → zetaSiteToFlag (flagToZetaSite f) ≡ f
flagZetaRoundtrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagZetaRoundtrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagZetaRoundtrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagZetaRoundtrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagZetaRoundtrip (Fabric.xNegativeFace , CubeFace.faceCentre) = refl
flagZetaRoundtrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagZetaRoundtrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagZetaRoundtrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagZetaRoundtrip (Fabric.xNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagZetaRoundtrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagZetaRoundtrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagZetaRoundtrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagZetaRoundtrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagZetaRoundtrip (Fabric.xPositiveFace , CubeFace.faceCentre) = refl
flagZetaRoundtrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagZetaRoundtrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagZetaRoundtrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagZetaRoundtrip (Fabric.xPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagZetaRoundtrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagZetaRoundtrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagZetaRoundtrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagZetaRoundtrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagZetaRoundtrip (Fabric.yNegativeFace , CubeFace.faceCentre) = refl
flagZetaRoundtrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagZetaRoundtrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagZetaRoundtrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagZetaRoundtrip (Fabric.yNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagZetaRoundtrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagZetaRoundtrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagZetaRoundtrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagZetaRoundtrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagZetaRoundtrip (Fabric.yPositiveFace , CubeFace.faceCentre) = refl
flagZetaRoundtrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagZetaRoundtrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagZetaRoundtrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagZetaRoundtrip (Fabric.yPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagZetaRoundtrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagZetaRoundtrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagZetaRoundtrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagZetaRoundtrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagZetaRoundtrip (Fabric.zNegativeFace , CubeFace.faceCentre) = refl
flagZetaRoundtrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagZetaRoundtrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagZetaRoundtrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagZetaRoundtrip (Fabric.zNegativeFace , (CubeFace.facePuncture CubeFace.posPos)) = refl
flagZetaRoundtrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negNeg)) = refl
flagZetaRoundtrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negZero)) = refl
flagZetaRoundtrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.negPos)) = refl
flagZetaRoundtrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.zeroNeg)) = refl
flagZetaRoundtrip (Fabric.zPositiveFace , CubeFace.faceCentre) = refl
flagZetaRoundtrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.zeroPos)) = refl
flagZetaRoundtrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posNeg)) = refl
flagZetaRoundtrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posZero)) = refl
flagZetaRoundtrip (Fabric.zPositiveFace , (CubeFace.facePuncture CubeFace.posPos)) = refl

zetaFlagRoundtrip : ∀ z → flagToZetaSite (zetaSiteToFlag z) ≡ z
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspNegOne SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspZero SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspZero SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspZero SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspPosOne SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspNegOne SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspZero SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspZero SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspZero SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspPosOne SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspNegOne SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspNegOne SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspNegOne SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspZero SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspZero SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspZero SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspPosOne SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspPosOne SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspPosOne SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspNegOne SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspNegOne SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspNegOne SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspZero SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspZero SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspZero SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspPosOne SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspPosOne SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspZero SSP.sspPosOne SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspNegOne SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspZero SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspZero SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspZero SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspPosOne SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.inverseZetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspNegOne SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspZero SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspZero SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspZero SSP.sspPosOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspPosOne SSP.sspZero)) = refl
zetaFlagRoundtrip (Zeta54.zeta54Site Zeta54.zetaSheet (Fabric.ternary27Point SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne)) = refl

relativeZetaSite : R.Role → CubeFace.FaceIncidence54 → Zeta54.Zeta54Site
relativeZetaSite r f = flagToZetaSite (roleUnframe r f)

relativeZetaInvariant : ∀ r f →
  relativeZetaSite (R.nextRole r) (flagRotate f) ≡ relativeZetaSite r f
relativeZetaInvariant r f = cong flagToZetaSite (relativeFlagInvariant r f)

relativeZetaReopen : ∀ r f →
  roleFrame r (zetaSiteToFlag (relativeZetaSite r f)) ≡ f
relativeZetaReopen r f =
  trans (cong (roleFrame r) (flagZetaRoundtrip (roleUnframe r f))) (relativeFlagReopen r f)

-- Apply the existing zero-gluing consumer to the actual relative site.
relativeShem53 : R.Role → CubeFace.FaceIncidence54 → Shem53.ZeroGlued53
relativeShem53 r f = Shem53.glue (relativeZetaSite r f)

relativeShemInvariant : ∀ r f →
  relativeShem53 (R.nextRole r) (flagRotate f) ≡ relativeShem53 r f
relativeShemInvariant r f = cong Shem53.glue (relativeZetaInvariant r f)
