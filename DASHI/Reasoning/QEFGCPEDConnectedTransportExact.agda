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
