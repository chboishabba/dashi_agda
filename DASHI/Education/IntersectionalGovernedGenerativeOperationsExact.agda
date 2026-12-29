module DASHI.Education.IntersectionalGovernedGenerativeOperationsExact where

-- Johl Brown / DASHI candidate generative methodology.
-- Source motivation: Leslie, Brown & Larsen, DOI 10.1177/07319487241251730
-- (primary, vicarious and primary-adjacent experiences); canonical Alice
-- corpus and seven Digital ESD principles; John Anthony Brown programme.
-- No empirical commutation, operation minimality or authority inferred.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (cong)
import DASHI.Core.GovernedDiagramCore as G
import DASHI.Core.IntersectionalNonFactorability as F
import DASHI.Biology.ParentAllyshipMultiObserverBridge as Ally
import DASHI.Ontology.ProgenitorParentAllyshipAuthorityBridgeExact as Authority
import DASHI.Education.DigitalESDTransferablePedagogicalPrinciplesExact as P
import DASHI.Education.DigitalESDOpenAxisStudyPartWorldExact as W
import DASHI.Education.DigitalESDDependencyScopedWorldRevisionExact as Rev
import DASHI.Education.DigitalESDConnectedTimeFibreHyperfabricExact as Time

-- Commutation at a coarse consumer is necessary but not sufficient for
-- commutation before the quotient. A separating consumer reflects equality.
projectCommutes :
  {X D Q : Set} {f g : X → D} (q : D → Q) →
  ((x : X) → f x ≡ g x) → (x : X) → q (f x) ≡ q (g x)
projectCommutes q h x = cong q (h x)

reflectCommutes :
  {X D Q : Set} {f g : X → D} (q : D → Q) →
  ((u v : D) → q u ≡ q v → u ≡ v) →
  ((x : X) → q (f x) ≡ q (g x)) → (x : X) → f x ≡ g x
reflectCommutes q separates h x = separates _ _ (h x)

-- Shared question answers are distinct from experience carriers.
data Answer : Set where yes no unknown : Answer
data Comparison : Set where agrees disagrees unresolved : Comparison

compare : Answer → Answer → Comparison
compare unknown _ = unresolved
compare _ unknown = unresolved
compare yes yes = agrees
compare no no = agrees
compare yes no = disagrees
compare no yes = disagrees

record Situation : Set where
  constructor situated
  field
    childReport adjacentReport : Answer
open Situation public

-- Separate evidence routes, not a function deriving parental experience
-- from child's experience. Reports concern the SAME declared question.
allyshipSquare : G.GovernedSquare
allyshipSquare = record
  { A = Situation ; B = Answer ; C = Answer ; D = Answer
  ; top = childReport ; left = adjacentReport
  ; right = λ x → x ; bottom = λ x → x
  ; Commutes = λ x → childReport x ≡ adjacentReport x
  ; Residual = λ _ → Comparison
  ; comparisonNeverMeansTruth = true ; residualPromotesTruth = false
  }

allyshipResidual : G.ResidualSquareWitness allyshipSquare
allyshipResidual = G.residualSquareWitness
  (λ x → compare (childReport x) (adjacentReport x))

disagreement : Situation
disagreement = situated yes no

noncommutation :
  G.TopRight allyshipSquare disagreement ≡
  G.LeftBottom allyshipSquare disagreement → ⊥
noncommutation ()

noGlobalAllyshipCommutation : G.CommutingSquareWitness allyshipSquare → ⊥
noGlobalAllyshipCommutation w = noncommutation (G.commutes w disagreement)

-- Even equal unknown endpoints are unresolved, not corroboration.
equalUnknownUnresolved : compare unknown unknown ≡ unresolved
equalUnknownUnresolved = refl

-- A coarse administrative record can appear to commute by erasure.
contactLogged : Answer → Bool
contactLogged _ = true

coarseAlwaysCommutes :
  (x : Situation) →
  contactLogged (G.TopRight allyshipSquare x) ≡
  contactLogged (G.LeftBottom allyshipSquare x)
coarseAlwaysCommutes x = refl

-- Candidate shared operation alphabet; recipes are not empirical
-- derivations and do not bound the arity of the open world.
data Operation : Set where
  observe compareViews govern enact returnEvidence : Operation

recipe : P.TransferablePedagogicalPrinciple → List Operation
recipe P.situatedRelationalEngagement =
  observe ∷ compareViews ∷ govern ∷ enact ∷ []
recipe P.feedbackAsRevisableSignal =
  observe ∷ compareViews ∷ returnEvidence ∷ []
recipe P.constitutiveLearnerAgency =
  observe ∷ govern ∷ enact ∷ returnEvidence ∷ []
recipe P.adaptiveSupportWithLocalChoice =
  observe ∷ compareViews ∷ govern ∷ enact ∷ returnEvidence ∷ []
recipe P.pluralSituatedObservers =
  observe ∷ compareViews ∷ []
recipe P.contextualCustodianship =
  observe ∷ compareViews ∷ govern ∷ returnEvidence ∷ []
recipe P.iterativeEvidenceReturnAndRecharting =
  observe ∷ compareViews ∷ govern ∷ enact ∷ returnEvidence ∷ []

-- P4 and P7 share a schedule, not an empirical mechanism or identical
-- semantic contract. Recipe equality does not determine the principle.
sameSchedule47 :
  recipe P.adaptiveSupportWithLocalChoice ≡
  recipe P.iterativeEvidenceReturnAndRecharting
sameSchedule47 = refl

different47 :
  P.adaptiveSupportWithLocalChoice ≡
  P.iterativeEvidenceReturnAndRecharting → ⊥
different47 ()

recipeCollision : F.NonFactorabilityWitness recipe
  (λ (p : P.TransferablePedagogicalPrinciple) → p)
recipeCollision = F.nonFactorabilityWitness
  P.adaptiveSupportWithLocalChoice
  P.iterativeEvidenceReturnAndRecharting sameSchedule47 different47

-- Typed operation contracts retain an open-axis world. Their semantic
-- contents must be supplied by the actual application, not these recipes.
record ResearchOperations (scope : W.StudyWorldScope) : Set₂ where
  field
    currentWorld : W.AccountedStudyWorld scope
    Observation ComparisonResult Decision Action Returned : Set
    observeWorld : W.AccountedStudyWorld scope → Observation
    compareObserved : Observation → ComparisonResult
    -- Permission is independent of measurement/observer agreement.
    Permitted : ComparisonResult → Decision → Set
    enactDecision : (c : ComparisonResult) (d : Decision) →
      Permitted c d → Action
    returnAction : Action → Returned
    reviseWorld : Returned → W.AccountedStudyWorld scope
    -- Revisions must pay actual dependency-derived obligations.
    Artifact : Set
    Depends : Artifact → Artifact → Set
    revisionReceipt : (r : Returned) →
      Rev.DependencyGovernedResearchWorldRevision scope Artifact Depends
        currentWorld (reviseWorld r)

-- Minimal synthetic action square: authority is not inferred from a
-- positive feedback signal. Refusal discovered before action can prevent
-- action; discovering it afterwards cannot erase the historical action.
data Choice : Set where permits refuses : Choice
data History : Set where notActed acted : History
record Stage : Set where
  constructor stage
  field
    actualChoice recordedChoice : Choice
    history : History
open Stage public

refresh : Stage → Stage
refresh (stage a r h) = stage a a h

perform : Stage → Stage
perform (stage a permits h) = stage a permits acted
perform (stage a refuses h) = stage a refuses h

lateRefusal : Stage
lateRefusal = stage refuses permits notActed

beforeAct : Stage
beforeAct = perform (refresh lateRefusal)

afterAct : Stage
afterAct = refresh (perform lateRefusal)

sameFinalRecordedChoice : recordedChoice beforeAct ≡ recordedChoice afterAct
sameFinalRecordedChoice = refl

differentHistory : history beforeAct ≡ history afterAct → ⊥
differentHistory ()

historyCollision : F.NonFactorabilityWitness recordedChoice history
historyCollision = F.nonFactorabilityWitness beforeAct afterAct
  sameFinalRecordedChoice differentHistory

-- Negative control only: the stale action is NOT an admitted action via
-- ResearchOperations.Permitted. A real system needs time-bound authority
-- and revalidation, not merely a current flag.

canonicalAllyship = Ally.canonicalParentAllyshipMultiObserverBridge
canonicalAuthority = Authority.canonicalFamilyAgencyAuthorityBoundary
canonicalTime = Time.canonicalTemporalLineageOwner


-- A stronger three-channel source interpretation, keeping primary voice,
-- disclosure-mediated evidence and own allyship observation distinct.
-- An unknown mediated report does not imply unknown primary experience.
record PrimaryChannel : Set where
  constructor primary
  field primaryAnswer : Answer

record VicariousChannel : Set where
  constructor vicarious
  field disclosedAnswer : Answer

record AdjacentChannel : Set where
  constructor adjacent
  field ownAnswer : Answer

record ThreeChannelSituation : Set where
  constructor threeChannels
  field
    primaryChannel : PrimaryChannel
    vicariousChannel : VicariousChannel
    adjacentChannel : AdjacentChannel

open ThreeChannelSituation public

mediatedQuestion : ThreeChannelSituation → Answer
mediatedQuestion x = VicariousChannel.disclosedAnswer (vicariousChannel x)

adjacentQuestion : ThreeChannelSituation → Answer
adjacentQuestion x = AdjacentChannel.ownAnswer (adjacentChannel x)

threeChannelSquare : G.GovernedSquare
threeChannelSquare = record
  { A = ThreeChannelSituation
  ; B = VicariousChannel ; C = AdjacentChannel ; D = Answer
  ; top = vicariousChannel ; left = adjacentChannel
  ; right = VicariousChannel.disclosedAnswer
  ; bottom = AdjacentChannel.ownAnswer
  ; Commutes = λ x → mediatedQuestion x ≡ adjacentQuestion x
  ; Residual = λ _ → Comparison
  ; comparisonNeverMeansTruth = true ; residualPromotesTruth = false
  }

threeChannelResidual : G.ResidualSquareWitness threeChannelSquare
threeChannelResidual = G.residualSquareWitness
  (λ x → compare (mediatedQuestion x) (adjacentQuestion x))

hiddenPrimaryYes hiddenPrimaryNo : ThreeChannelSituation
hiddenPrimaryYes = threeChannels (primary yes) (vicarious unknown) (adjacent yes)
hiddenPrimaryNo = threeChannels (primary no) (vicarious unknown) (adjacent yes)

record ParentalView : Set where
  constructor parentalView
  field mediated : VicariousChannel
        own : AdjacentChannel

parentalObserve : ThreeChannelSituation → ParentalView
parentalObserve x = parentalView (vicariousChannel x) (adjacentChannel x)

primaryQuestion : ThreeChannelSituation → Answer
primaryQuestion x = PrimaryChannel.primaryAnswer (primaryChannel x)

differentPrimary : primaryQuestion hiddenPrimaryYes ≡ primaryQuestion hiddenPrimaryNo → ⊥
differentPrimary ()

parentalViewCollision : F.NonFactorabilityWitness parentalObserve primaryQuestion
parentalViewCollision = F.nonFactorabilityWitness hiddenPrimaryYes hiddenPrimaryNo refl differentPrimary

parentalViewInsufficient : F.FactorsThrough parentalObserve primaryQuestion → ⊥
parentalViewInsufficient = F.witnessRulesOutEveryFlatFactorisation parentalViewCollision

-- For the whole synthetic authority carrier, the current-choice view
-- commutes; the historical view need not.
choiceSquare : G.GovernedSquare
choiceSquare = record
  { A = Stage ; B = Stage ; C = Stage ; D = Stage
  ; top = refresh ; left = perform ; right = perform ; bottom = refresh
  ; Commutes = λ x → perform (refresh x) ≡ refresh (perform x)
  ; Residual = λ x → history (perform (refresh x)) ≡ history (refresh (perform x)) → ⊥
  ; comparisonNeverMeansTruth = true ; residualPromotesTruth = false
  }

recordedChoiceCommutes : (x : Stage) →
  recordedChoice (G.TopRight choiceSquare x) ≡ recordedChoice (G.LeftBottom choiceSquare x)
recordedChoiceCommutes (stage permits permits h) = refl
recordedChoiceCommutes (stage permits refuses h) = refl
recordedChoiceCommutes (stage refuses permits h) = refl
recordedChoiceCommutes (stage refuses refuses h) = refl

choiceSquareNotGloballyCommuting : G.CommutingSquareWitness choiceSquare → ⊥
choiceSquareNotGloballyCommuting w =
  differentHistory (cong history (G.commutes w lateRefusal))
