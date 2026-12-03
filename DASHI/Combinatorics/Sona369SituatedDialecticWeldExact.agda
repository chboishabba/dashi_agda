module DASHI.Combinatorics.Sona369SituatedDialecticWeldExact where

open import DASHI.Core.Prelude
import Data.Nat.Properties as N
import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.ComputerScience.BalancedTernaryC2C3DihedralCodecBridgeExact as D
import DASHI.Combinatorics.Sona369RabbitNarrativeExact as R
import DASHI.Reasoning.DialecticInvariantGeometry as Dial
import DASHI.Core.ArgumentResponseNonGeometricOppositeBidiExact as Arg
import DASHI.Core.ExperimentalOutcomeOrientationBackpropagationBidiExact as Back
import DASHI.Reasoning.TrialecticAttachedTwoCellExact as Cell
import DASHI.Reasoning.TrialecticBoundaryFaceNonfactorabilityExact as Face
import DASHI.Core.CoarseFineRelativeFibreExact as CF
import DASHI.Core.RelationalEpistemicProcessSourceBridgeExact as Process
import DASHI.Culture.IndigenousKnowledgeStoryTwoEyedSeeingBidiExact as Situated
import DASHI.Culture.KimmererTwoEyedSeeingInterpretationBoundaryExact as Two
import DASHI.Culture.KimmererNarrativeMetaphorCalibrationExact as Calibration
import DASHI.Interop.SweetgrassCarrierSpine as Sweetgrass

-- DASHI consumer of the Sona schematic classifier; not a formalization of
-- Indigenous epistemologies, a claim of cultural equivalence or endorsement.
-- Source ancestry remains in the existing owners: Mi'kmaw Elder Albert
-- Marshall's Two-Eyed Seeing; Bartlett, Marshall & Marshall (2012);
-- Robin Wall Kimmerer; Tyson Yunkaporta; Cokwe/Lunda and neighbouring Sona
-- practitioners and Gerdes' published mathematical analysis.

-- Access demands are predicates, not complementary propositions.
accessField : Dial.DialecticField R.Sites
accessField = Dial.dialecticField observe
  where
  observe : Dial.Stance → Dial.Predicate R.Sites
  observe Dial.thesisSide s = R.opens (R.b s)
  observe Dial.antithesisSide s = R.opens (R.c s)

bothOpen neitherOpen : R.Sites
bothOpen = R.sites SSP.sspPosOne SSP.sspPosOne SSP.sspZero SSP.sspZero
neitherOpen = R.precursor

bothDemandsCompatible : Dial.common accessField bothOpen ≡ true
bothDemandsCompatible = refl

bothDemandNeitherSatisfied : Dial.thesis accessField neitherOpen ≡ false
bothDemandNeitherSatisfied = refl

otherDemandAlsoFalse : Dial.antithesis accessField neitherOpen ≡ false
otherDemandAlsoFalse = refl

commonUnderStanceSwap : (s : R.Sites) →
  Dial.common (Dial.swap accessField) s ≡ Dial.common accessField s
commonUnderStanceSwap = Dial.common-swap-invariant accessField

corridorIsDisagreement : (s : R.Sites) →
  Dial.corridor accessField s ≡ Dial.disagreement accessField s
corridorIsDisagreement = Dial.corridor-is-disagreement accessField

-- Swap labelled actor sites in the finite chart; not a planar isometry.
swapRoles : R.Sites → R.Sites
swapRoles (R.sites b c d e) = R.sites c b d e

swapRolesInvolutive : (s : R.Sites) → swapRoles (swapRoles s) ≡ s
swapRolesInvolutive (R.sites b c d e) = refl

swapPreservesStrands : (s : R.Sites) →
  R.strandCount (swapRoles s) ≡ R.strandCount s
swapPreservesStrands (R.sites b c d e)
  rewrite N.+-comm (R.splits c) (R.splits b) = refl

antipode : R.Sites → R.Sites
antipode (R.sites b c d e) =
  R.sites (D.antipode b) (D.antipode c) (D.antipode d) (D.antipode e)

roleExchangeNotAntipode : swapRoles R.rabbit ≡ antipode R.rabbit → ⊥
roleExchangeNotAntipode ()

roleExchangeOneCircuit : R.strandCount (swapRoles R.rabbit) ≡ 1
roleExchangeOneCircuit = refl

antipodeTwoCircuits : R.strandCount (antipode R.rabbit) ≡ 2
antipodeTwoCircuits = refl

antipodeNobodyAccess : R.access (antipode R.rabbit) ≡ R.access R.precursor
antipodeNobodyAccess = refl

-- Same unchanged geometry can receive distinct structured responses.
-- E.g. an evidence challenge to the screenshot versus a qualification of the
-- schematic model. Do not infer historical causality or normative stance.
record Reviewed : Set where
  constructor reviewed
  field
    geometry : R.Sites
    response : Arg.ResponseKind
open Reviewed public

responseTarget : Reviewed → Back.ReopenCoordinate
responseTarget x = Arg.responseReopens (response x)

reviewReopening : CF.CoarseFineReopening Reviewed
reviewReopening = CF.coarseFineReopening R.Sites Arg.ResponseKind
  geometry response reviewed (λ { (reviewed g r) → refl })

responseNotGeometric : CF.FineSensitiveConsumer reviewReopening responseTarget
responseNotGeometric = CF.fineSensitiveConsumer
  (reviewed R.rabbit Arg.challengeEvidence)
  (reviewed R.rabbit Arg.acceptWithQualification)
  refl (λ ()) "same Sona schematic; observation versus consumer reopening"

-- Attach a synthetic collective reading without claiming it follows from
-- geometry or from the attested rabbit story. Reuse the actual trialectic cell.
record CollectiveReading : Set where
  constructor collectiveReading
  field
    drawing : R.Sites
    relation : Cell.TrialecticAttachedTwoCell
open CollectiveReading public

collectiveCoarse : CollectiveReading → R.Sites × Face.TrialecticBoundary
collectiveCoarse x = drawing x , Cell.boundary (relation x)

collectiveFine : CollectiveReading → Face.TriadicFaceRelation
collectiveFine x = Cell.attachedFace (relation x)

collectiveReopen : (R.Sites × Face.TrialecticBoundary) →
  Face.TriadicFaceRelation → CollectiveReading
collectiveReopen (g , b) f =
  collectiveReading g (Cell.trialectic-attached-two-cell b f)

collectiveReopening : CF.CoarseFineReopening CollectiveReading
collectiveReopening = CF.coarseFineReopening
  (R.Sites × Face.TrialecticBoundary) Face.TriadicFaceRelation
  collectiveCoarse collectiveFine collectiveReopen
  (λ { (collectiveReading g (Cell.trialectic-attached-two-cell b f)) → refl })

collectiveNonDescent : CF.FineSensitiveConsumer collectiveReopening collectiveFine
collectiveNonDescent = CF.fineSensitiveConsumer
  (collectiveReading R.rabbit Cell.sameBoundaryDifferentAttachedFaceLeft)
  (collectiveReading R.rabbit Cell.sameBoundaryDifferentAttachedFaceRight)
  refl (λ ()) "synthetic collective reading: same drawing and dyadic boundary, distinct attached face"

-- The existing knowledge-carrier owner motivates retaining context, but its
-- finite medicinal examples are not Sona. Parameterize the actual context
-- instead of inventing custodial status or forcing a toy constructor.
record SituatedDrawing (Context : Set) : Set where
  constructor situatedDrawing
  field
    groundedDrawing : R.Grounded
    sourceContext : Context
open SituatedDrawing public

situatedReopening : (Context : Set) → CF.CoarseFineReopening (SituatedDrawing Context)
situatedReopening Context = CF.coarseFineReopening R.Grounded Context
  groundedDrawing sourceContext situatedDrawing
  (λ { (situatedDrawing g k) → refl })

-- Generic review interface only. It does not determine permissions or
-- justify the user's proposed response. Output retains context and predicate
-- alongside a diagnostic target, not a verdict or authorized action.
record ReviewInput (Context : Set) : Set where
  constructor reviewInput
  field
    drawingWithContext : SituatedDrawing Context
    requestedResponse : Arg.ResponseKind
open ReviewInput public

record ReviewReceipt (Context : Set) : Set where
  constructor reviewReceipt
  field
    retainedContext : SituatedDrawing Context
    retainedRelation : R.Access
    retainedResponse : Arg.ResponseKind
    diagnosticTarget : Back.ReopenCoordinate
open ReviewReceipt public

reviewProcess : (Context : Set) → Process.RelationalEpistemicProcess
  (ReviewInput Context) (SituatedDrawing Context) R.Access Arg.ResponseKind (ReviewReceipt Context)
reviewProcess Context = record
  { contextualise = drawingWithContext
  ; relate = λ i g → R.access (R.geometry (groundedDrawing g))
  ; reflect = λ i g a → requestedResponse i
  ; act = λ i g a response → reviewReceipt g a response (Arg.responseReopens response)
  }

-- Existing finite non-descent results are used with their original scopes.
knowledgeProvenanceNonDescent = Situated.propositionCannotRecoverProvenance
knowledgePermissionNonDescent = Situated.propositionCannotRecoverPermission
knowledgeObligationNonDescent = Situated.propositionCannotRecoverObligation
sharedObservationNonDescent = Two.sharedObservationDoesNotRecoverProvenance
calibrationNonDescent = Calibration.calibratedMeaningDoesNotDescendThroughInitialReading
sweetgrassAttribution = Sweetgrass.sweetgrassAttribution
