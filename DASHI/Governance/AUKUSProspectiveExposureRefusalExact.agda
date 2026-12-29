module DASHI.Governance.AUKUSProspectiveExposureRefusalExact where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)

import DASHI.Core.AttributedSourceCore as Source
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Governance.AUKUSEmbeddedAuthorityCommandNoncollapseExact as Authority
import DASHI.Governance.IRISDenaPublicAttributionSovereigntyExact as Public
import DASHI.Governance.IRISDenaInternationalPoliticalAttributionExact as Political

-- Abstract prospective institutional exposure model, not a military
-- operational timeline or an estimate of the actual Australian veto.
-- The observer is a national institution, the deadline is the point at
-- which institutional association arises, not when media first report it.

and : Bool → Bool → Bool
and true b = b
and false b = false

not : Bool → Bool
not true = false
not false = true

record DecisionWindow : Set where
  constructor decision-window
  field
    nominalRefusalRight : Bool
    timelyKnowledge : Bool
    authorisedDecisionBeforeExposure : Bool
    feasibleImplementationBeforeExposure : Bool

open DecisionWindow

-- Conditional on an episode that would associate the embedded institution
-- with the host's action. The choice is whether to exercise a prospective
-- prevention mechanism. This does not model every real-world alternative.
data Choice : Set where
  remain withdraw : Choice

window : DecisionWindow → Bool
window w = and (nominalRefusalRight w)
  (and (timelyKnowledge w)
    (and (authorisedDecisionBeforeExposure w)
      (feasibleImplementationBeforeExposure w)))

prevented : DecisionWindow → Choice → Bool
prevented w remain = false
prevented w withdraw = window w

associationAtEpisode : DecisionWindow → Choice → Bool
associationAtEpisode w choice = not (prevented w choice)

validWindowAllowsPrevention : (w : DecisionWindow) →
  window w ≡ true → associationAtEpisode w withdraw ≡ false
validWindowAllowsPrevention w proof rewrite proof = refl

closedWindowForcesAssociation : (w : DecisionWindow) (choice : Choice) →
  window w ≡ false → associationAtEpisode w choice ≡ true
closedWindowForcesAssociation w remain proof = refl
closedWindowForcesAssociation w withdraw proof rewrite proof = refl

openCandidate closedCandidate : DecisionWindow
openCandidate = decision-window true true true true
closedCandidate = decision-window true false true true

differentPrevention :
  prevented openCandidate withdraw ≡ prevented closedCandidate withdraw → ⊥
differentPrevention ()

rightCannotDeterminePrevention :
  Descent.ConsumerNonDescentWitness nominalRefusalRight (λ w → prevented w withdraw)
rightCannotDeterminePrevention =
  Descent.consumerNonDescentWitness openCandidate closedCandidate refl differentPrevention

-- Later withdrawal changes prospective embedding, not the retained record
-- of past institutional association. Later correction can change claims
-- about history, but not the historical event itself.
record ExposureHistory : Set where
  constructor exposure-history
  field
    pastAssociation : Bool
    prospectiveEmbedding : Bool

open ExposureHistory

withdrawForFuture : ExposureHistory → ExposureHistory
withdrawForFuture h = exposure-history (pastAssociation h) false

pastAssociationPreserved : (h : ExposureHistory) →
  pastAssociation (withdrawForFuture h) ≡ pastAssociation h
pastAssociationPreserved h = refl

futureEmbeddingEndsInModel : (h : ExposureHistory) →
  prospectiveEmbedding (withdrawForFuture h) ≡ false
futureEmbeddingEndsInModel h = refl

-- Distinguish the scope and evidentiary role of official claims.
data Scope : Set where
  openingStrikes denaDisclosure ongoingRotations armedConflictFramework regionalAUKUS : Scope

record ScopedStatement (s : Scope) : Set where
  constructor scoped-statement
  field
    source : Source.AttributedSource

marlesNoAdvanceNotice : ScopedStatement openingStrikes
marlesNoAdvanceNotice = scoped-statement (Source.mkNoDOISource
  "Richard Marles" "Radio Interview, ABC Radio National"
  "Defence Ministers" "2026-03-02"
  "https://www.minister.defence.gov.au/transcripts/2026-03-02/radio-interview-abc-radio-national"
  Source.governmentSource
  "Minister says Australia was not advised in advance of the opening strikes and did not expect notice. Not evidence about Dena-specific prior notice."
  Source.publicAttribution)

wongDisclosure : ScopedStatement denaDisclosure
wongDisclosure = scoped-statement (Source.mkNoDOISource
  "Penny Wong" "Senate Hansard"
  "Parliament of Australia" "2026-03-10"
  "https://www.aph.gov.au/Parliamentary_Business/Hansard/Hansard_Display?bid=chamber%2Fhansards%2F29208%2F&sid=0074"
  Source.governmentSource
  "Search-indexed parliamentary statement describes the 6 March NSC meeting and disclosure decision; full page inaccessible during this review. Not a record of initial awareness."
  Source.publicAttribution)

conroyRotations : ScopedStatement ongoingRotations
conroyRotations = scoped-statement (Source.mkNoDOISource
  "Pat Conroy" "Press Conference, Canberra"
  "Defence Ministers" "2026-03-11"
  "https://www.minister.defence.gov.au/transcripts/2026-03-11/press-conference-canberra"
  Source.governmentSource
  "Minister expresses intention to continue training rotations and confidence in existing national safeguards. No operative recall threshold disclosed."
  Source.publicAttribution)

warPowersResponse : ScopedStatement armedConflictFramework
warPowersResponse = scoped-statement (Source.mkNoDOISource
  "Australian Government" "Government's response to the inquiry into international armed conflict decision making"
  "Defence Ministers" "2023-08-08"
  "https://www.minister.defence.gov.au/media-releases/2023-08-08/governments-response-inquiry-into-international-armed-conflict-decision-making"
  Source.governmentSource
  "Government agreed to ministerial statements in both Houses to inform timely debate on executive decisions to engage in major operations as a party to armed conflict; not a blanket prior parliamentary approval rule."
  Source.publicAttribution)

malaysiaPosition : ScopedStatement regionalAUKUS
malaysiaPosition = scoped-statement (Source.mkNoDOISource
  "Ministry of Foreign Affairs Malaysia" "Enhanced trilateral security partnership between Australia, the United Kingdom and the United States of America (AUKUS)"
  "Ministry of Foreign Affairs Malaysia" "2023-03-14"
  "https://www.kln.gov.my/web/guest/-/enhanced-trilateral-security-partnership-between-australia-the-united-kingdom-and-the-united-states-of-america-aukus-"
  Source.governmentSource
  "Malaysia reiterates respect for its own regime and regional legal arrangements, and transparency and restraint. Predates Dena, not a response to it."
  Source.publicAttribution)

openingNotDenaDisclosure : openingStrikes ≡ denaDisclosure → ⊥
openingNotDenaDisclosure ()

-- These four actual-case inputs remain unacquired at episode scope.
data EvidenceStatus : Set where
  unacquired acquired : EvidenceStatus

denaAdvanceNotice denaPreExposureDecision denaFeasibleRecall denaOperativeRight : EvidenceStatus
denaAdvanceNotice = unacquired
denaPreExposureDecision = unacquired
denaFeasibleRecall = unacquired
denaOperativeRight = unacquired

-- Keep original evidence, not a replacement based on the abstract model.
retainedPublicAssociation : Public.AssociationReceipt
retainedPublicAssociation = Public.canonicalAssociation

retainedAuthorityResidual : Authority.PrimaryDocumentResidual
retainedAuthorityResidual = Authority.mouResidual

retainedIranAlignment :
  Political.PoliticalReceipt Political.iranGovernment Political.widerConflict Political.attributesAlignment
retainedIranAlignment = Political.iranAlignment
