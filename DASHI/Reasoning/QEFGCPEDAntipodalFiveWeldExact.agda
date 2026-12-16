module DASHI.Reasoning.QEFGCPEDAntipodalFiveWeldExact where

-- Johl Brown / DASHI: original antipodal-five, pointed 369 and signed
-- residual/refinement programme; donor PR #1581 and earlier orbit owners.
-- James Michael DuPont: five-stage QEF_GCPED image (13 December 2026);
-- JD Redding: converse triangle proposal; not authors of the antipodal-five.
-- Classical orbit/stabilizer: Serre, DOI 10.1007/978-1-4684-9458-7.
-- New DASHI extension: selected stage chart, lift and exact obstruction.
-- Chart order is a proposed coordinate assignment, not intrinsic semantics.

open import DASHI.Core.Prelude
import DASHI.Reasoning.QEFGCPEDProceduralRelayExact as Relay
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as O
import DASHI.Foundations.SSPTritCarrier as T
import DASHI.Foundations.BalancedTernaryAntipodalResidualCodecExact as C
import DASHI.Foundations.BalancedTernaryPointedDepthRefinementExact as Depth
import DASHI.Foundations.Base369FiveModePhaseQuotientExact as P
import DASHI.Foundations.TernaryNineAntipodalD4SeparationExact as Separation
import Data.Vec as Vec

stageClass : Relay.Stage → O.AntipodalClass9
stageClass Relay.invitation = O.firstAxis9
stageClass Relay.psalmody = O.sameSignDiagonal9
stageClass Relay.reading = O.centre9
stageClass Relay.canticle = O.oppositeSignDiagonal9
stageClass Relay.dismissal = O.secondAxis9

classStage : O.AntipodalClass9 → Relay.Stage
classStage O.firstAxis9 = Relay.invitation
classStage O.sameSignDiagonal9 = Relay.psalmody
classStage O.centre9 = Relay.reading
classStage O.oppositeSignDiagonal9 = Relay.canticle
classStage O.secondAxis9 = Relay.dismissal

stageRoundTrip : ∀ s → classStage (stageClass s) ≡ s
stageRoundTrip Relay.invitation = refl
stageRoundTrip Relay.psalmody = refl
stageRoundTrip Relay.reading = refl
stageRoundTrip Relay.canticle = refl
stageRoundTrip Relay.dismissal = refl

classRoundTrip : ∀ q → stageClass (classStage q) ≡ q
classRoundTrip O.firstAxis9 = refl
classRoundTrip O.sameSignDiagonal9 = refl
classRoundTrip O.centre9 = refl
classRoundTrip O.oppositeSignDiagonal9 = refl
classRoundTrip O.secondAxis9 = refl

-- Phase permutation of a chart, NOT a proof of evidence-gated progression.
advance : Relay.Stage → Relay.Stage
advance Relay.invitation = Relay.psalmody
advance Relay.psalmody = Relay.reading
advance Relay.reading = Relay.canticle
advance Relay.canticle = Relay.dismissal
advance Relay.dismissal = Relay.invitation

retreat : Relay.Stage → Relay.Stage
retreat Relay.invitation = Relay.dismissal
retreat Relay.psalmody = Relay.invitation
retreat Relay.reading = Relay.psalmody
retreat Relay.canticle = Relay.reading
retreat Relay.dismissal = Relay.canticle

reverseStage : Relay.Stage → Relay.Stage
reverseStage Relay.invitation = Relay.dismissal
reverseStage Relay.psalmody = Relay.canticle
reverseStage Relay.reading = Relay.reading
reverseStage Relay.canticle = Relay.psalmody
reverseStage Relay.dismissal = Relay.invitation

advanceRetreat : ∀ s → advance (retreat s) ≡ s
advanceRetreat Relay.invitation = refl
advanceRetreat Relay.psalmody = refl
advanceRetreat Relay.reading = refl
advanceRetreat Relay.canticle = refl
advanceRetreat Relay.dismissal = refl

retreatAdvance : ∀ s → retreat (advance s) ≡ s
retreatAdvance Relay.invitation = refl
retreatAdvance Relay.psalmody = refl
retreatAdvance Relay.reading = refl
retreatAdvance Relay.canticle = refl
retreatAdvance Relay.dismissal = refl

advanceFive : ∀ s → advance (advance (advance (advance (advance s)))) ≡ s
advanceFive Relay.invitation = refl
advanceFive Relay.psalmody = refl
advanceFive Relay.reading = refl
advanceFive Relay.canticle = refl
advanceFive Relay.dismissal = refl

reverseTwice : ∀ s → reverseStage (reverseStage s) ≡ s
reverseTwice Relay.invitation = refl
reverseTwice Relay.psalmody = refl
reverseTwice Relay.reading = refl
reverseTwice Relay.canticle = refl
reverseTwice Relay.dismissal = refl

reverseAdvance : ∀ s → reverseStage (advance (reverseStage s)) ≡ retreat s
reverseAdvance Relay.invitation = refl
reverseAdvance Relay.psalmody = refl
reverseAdvance Relay.reading = refl
reverseAdvance Relay.canticle = refl
reverseAdvance Relay.dismissal = refl

-- Two different involutions: sign orientation at fixed stage vs reversal
-- of the stage order. Neither is logical negation or an accept/reject gate.
OrientedStage : Set
OrientedStage = Relay.Stage × C.Orientation2

flipOrientation : C.Orientation2 → C.Orientation2
flipOrientation C.direct = C.counter
flipOrientation C.counter = C.direct

flip : OrientedStage → OrientedStage
flip (s , o) = s , flipOrientation o

liftAdvance : OrientedStage → OrientedStage
liftAdvance (s , o) = advance s , o

flipTwice : ∀ x → flip (flip x) ≡ x
flipTwice (s , C.direct) = refl
flipTwice (s , C.counter) = refl

liftCommutesFlip : ∀ x → liftAdvance (flip x) ≡ flip (liftAdvance x)
liftCommutesFlip (s , o) = refl

liftFive : ∀ x → liftAdvance (liftAdvance (liftAdvance (liftAdvance (liftAdvance x)))) ≡ x
liftFive (s , o) = cong (λ t → t , o) (advanceFive s)

-- Reuse original pointed ten-state carrier. The D4 labels here are
-- transported indices ONLY; Separation's non-identification is preserved.
stageMode : Relay.Stage → P.D4IrreducibleType
stageMode Relay.invitation = P.A2
stageMode Relay.psalmody = P.B1
stageMode Relay.reading = P.A1
stageMode Relay.canticle = P.B2
stageMode Relay.dismissal = P.E

modeStage : P.D4IrreducibleType → Relay.Stage
modeStage P.A2 = Relay.invitation
modeStage P.B1 = Relay.psalmody
modeStage P.A1 = Relay.reading
modeStage P.B2 = Relay.canticle
modeStage P.E = Relay.dismissal

stageModeRoundTrip : ∀ s → modeStage (stageMode s) ≡ s
stageModeRoundTrip Relay.invitation = refl
stageModeRoundTrip Relay.psalmody = refl
stageModeRoundTrip Relay.reading = refl
stageModeRoundTrip Relay.canticle = refl
stageModeRoundTrip Relay.dismissal = refl

modeStageRoundTrip : ∀ m → stageMode (modeStage m) ≡ m
modeStageRoundTrip P.A2 = refl
modeStageRoundTrip P.B1 = refl
modeStageRoundTrip P.A1 = refl
modeStageRoundTrip P.B2 = refl
modeStageRoundTrip P.E = refl

toBinary : C.Orientation2 → P.BinaryOrientation
toBinary C.direct = P.negativeOrientation
toBinary C.counter = P.positiveOrientation

fromBinary : P.BinaryOrientation → C.Orientation2
fromBinary P.negativeOrientation = C.direct
fromBinary P.positiveOrientation = C.counter

binaryRoundTrip : ∀ o → fromBinary (toBinary o) ≡ o
binaryRoundTrip C.direct = refl
binaryRoundTrip C.counter = refl

orientationRoundTrip : ∀ o → toBinary (fromBinary o) ≡ o
orientationRoundTrip P.negativeOrientation = refl
orientationRoundTrip P.positiveOrientation = refl

toMode : OrientedStage → P.OrientedMode
toMode (s , o) = P.orientedMode (stageMode s) (toBinary o)

fromMode : P.OrientedMode → OrientedStage
fromMode (P.orientedMode m o) = modeStage m , fromBinary o

fromToMode : ∀ x → fromMode (toMode x) ≡ x
fromToMode (s , o) = cong₂ _,_ (stageModeRoundTrip s) (binaryRoundTrip o)

toFromMode : ∀ x → toMode (fromMode x) ≡ x
toFromMode (P.orientedMode m o) =
  cong₂ P.orientedMode (modeStageRoundTrip m) (orientationRoundTrip o)

encodePointed : OrientedStage → P.PointedNonary10
encodePointed x = P.orientedModeToPointedNonary (toMode x)

decodePointed : P.PointedNonary10 → OrientedStage
decodePointed x = fromMode (P.pointedNonaryToOrientedMode x)

decodeEncodePointed : ∀ x → decodePointed (encodePointed x) ≡ x
decodeEncodePointed x = trans
  (cong fromMode (P.orientedModeRoundTrip (toMode x))) (fromToMode x)

encodeDecodePointed : ∀ x → encodePointed (decodePointed x) ≡ x
encodeDecodePointed x = trans
  (cong P.orientedModeToPointedNonary (toFromMode (P.pointedNonaryToOrientedMode x)))
  (P.pointedNonaryRoundTrip x)

pointedAdvance : P.PointedNonary10 → P.PointedNonary10
pointedAdvance x = encodePointed (liftAdvance (decodePointed x))

pointedAdvanceIntertwines : ∀ x →
  pointedAdvance (encodePointed x) ≡ encodePointed (liftAdvance x)
pointedAdvanceIntertwines x = cong (λ y → encodePointed (liftAdvance y)) (decodeEncodePointed x)

readingDirect : encodePointed (Relay.reading , C.direct) ≡ P.ordinary0
readingDirect = refl

readingCounter : encodePointed (Relay.reading , C.counter) ≡ P.completionJ
readingCounter = refl

-- Original nine signed states, with centre fixed by antipode.
Nine : Set
Nine = T.SSPTrit × T.SSPTrit

anti : Nine → Nine
anti (a , b) = O.strictAntipode a , O.strictAntipode b

classify : Nine → O.AntipodalClass9
classify (a , b) = O.classifyAntipodal9 a b

centre : Nine
centre = T.sspZero , T.sspZero

representative : Relay.Stage → Nine
representative Relay.invitation = T.sspPosOne , T.sspZero
representative Relay.psalmody = T.sspPosOne , T.sspPosOne
representative Relay.reading = T.sspZero , T.sspZero
representative Relay.canticle = T.sspPosOne , T.sspNegOne
representative Relay.dismissal = T.sspZero , T.sspPosOne

raw : OrientedStage → Nine
raw (s , C.direct) = representative s
raw (s , C.counter) = anti (representative s)

rawClassExact : ∀ x → classify (raw x) ≡ stageClass (proj₁ x)
rawClassExact (Relay.invitation , C.direct) = refl
rawClassExact (Relay.invitation , C.counter) = refl
rawClassExact (Relay.psalmody , C.direct) = refl
rawClassExact (Relay.psalmody , C.counter) = refl
rawClassExact (Relay.reading , C.direct) = refl
rawClassExact (Relay.reading , C.counter) = refl
rawClassExact (Relay.canticle , C.direct) = refl
rawClassExact (Relay.canticle , C.counter) = refl
rawClassExact (Relay.dismissal , C.direct) = refl
rawClassExact (Relay.dismissal , C.counter) = refl

-- The original depth-two codec reopens the signed plane, not the
-- additional completion marker. The marker is only in PointedNonary10.
toWord : Nine → Depth.Word 2
toWord (a , b) = Vec._∷_ a (Vec._∷_ b Vec.[])

rawDepthReadback : ∀ x → Depth.decode (Depth.encode (toWord (raw x))) ≡ toWord (raw x)
rawDepthReadback x = Depth.decodeEncode (toWord (raw x))

readingCollapses : raw (Relay.reading , C.direct) ≡ raw (Relay.reading , C.counter)
readingCollapses = refl

advanceSeparatesReading : raw (liftAdvance (Relay.reading , C.direct)) ≡
  raw (liftAdvance (Relay.reading , C.counter)) → ⊥
advanceSeparatesReading ()

-- No map at all on the collapsed carrier can implement this lifted
-- advance, even without requiring invertibility or antipode commutation.
noRawAdvanceFactor : (f : Nine → Nine) →
  (∀ x → f (raw x) ≡ raw (liftAdvance x)) → ⊥
noRawAdvanceFactor f comm = advanceSeparatesReading
  (trans (sym (comm (Relay.reading , C.direct)))
    (trans (cong f readingCollapses) (comm (Relay.reading , C.counter))))

-- Stronger: any antipode-equivariant map fixes the centre, so no such
-- map can lift the five-cycle moving centre -> canticle (noncentral).
fixedIsCentre : ∀ x → anti x ≡ x → x ≡ centre
fixedIsCentre (T.sspNegOne , T.sspNegOne) ()
fixedIsCentre (T.sspNegOne , T.sspZero) ()
fixedIsCentre (T.sspNegOne , T.sspPosOne) ()
fixedIsCentre (T.sspZero , T.sspNegOne) ()
fixedIsCentre (T.sspZero , T.sspZero) refl = refl
fixedIsCentre (T.sspZero , T.sspPosOne) ()
fixedIsCentre (T.sspPosOne , T.sspNegOne) ()
fixedIsCentre (T.sspPosOne , T.sspZero) ()
fixedIsCentre (T.sspPosOne , T.sspPosOne) ()

centreNotCanticle : O.centre9 ≡ O.oppositeSignDiagonal9 → ⊥
centreNotCanticle ()

noEquivariantRawCycle : (f : Nine → Nine) →
  (∀ x → f (anti x) ≡ anti (f x)) →
  (∀ x → classify (f x) ≡ stageClass (advance (classStage (classify x)))) → ⊥
noEquivariantRawCycle f equiv comm = centreNotCanticle
  (trans (sym (cong classify (fixedIsCentre (f centre) (sym (equiv centre))))) (comm centre))

-- No geometric chart transition can supply a Relay constructor or
-- fabricate a new source witness. Evidence gates remain in Relay.
