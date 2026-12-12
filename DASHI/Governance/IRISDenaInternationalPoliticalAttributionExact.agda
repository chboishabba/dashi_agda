module DASHI.Governance.IRISDenaInternationalPoliticalAttributionExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
import DASHI.Core.AttributedSourceCore as Source
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Governance.IRISDenaPublicAttributionSovereigntyExact as Public
import DASHI.Governance.AUKUSPacificStrategicDependenceSafetyExact as Strategic

-- A named speaker's political claim is evidence of that claim, not of
-- its legal validity, consensus, causal origin or actual retaliation.
data Audience : Set where
  iranGovernment sriLankaGovernment indiaGovernment : Audience

data Scope : Set where
  denaEpisode gulfDeployment widerConflict : Scope

data Claim : Set where
  attributesAlignment rejectsDefensiveDistinction
    assertsNeutrality reportsRefusal : Claim

record PoliticalReceipt (a : Audience) (s : Scope) (c : Claim) : Set where
  constructor political-receipt
  field
    source : Source.AttributedSource

iranInterview : Source.AttributedSource
iranInterview = Source.mkNoDOISource
  "Esmaeil Baghaei, interviewed by Sarah Ferguson"
  "Iran's Foreign Ministry spokesperson: This is a war of self-defence"
  "ABC 7.30 transcript" "2026-03-19"
  "https://www.abc.net.au/news/2026-03-19/iran-s-foreign-spokesperson-speaks-out-/106475606"
  Source.newsSource
  "Named spokesperson rejects Australia's defensive distinction in response to the Gulf deployment; not a Dena-specific claim or evidence that an attack is lawful."
  Source.publicAttribution

iranAlignment : PoliticalReceipt iranGovernment widerConflict attributesAlignment
iranAlignment = political-receipt iranInterview

iranDefensiveRejection : PoliticalReceipt iranGovernment gulfDeployment rejectsDefensiveDistinction
iranDefensiveRejection = political-receipt iranInterview

sriLankaSpeech : Source.AttributedSource
sriLankaSpeech = Source.mkNoDOISource
  "President Anura Kumara Dissanayake"
  "The full speech delivered by President Anura Kumara Dissanayake in the Parliament today"
  "Sri Lanka Government News" "2026-03-20"
  "https://news.lk/current-affairs/the-full-speech-delivered-by-president-anura-kumara-dissanayake-in-the-parliament-today"
  Source.governmentSource
  "President reports declining both Iranian naval and US military access requests to preserve neutrality; also describes humanitarian rescue."
  Source.publicAttribution

sriLankaNeutrality : PoliticalReceipt sriLankaGovernment widerConflict assertsNeutrality
sriLankaNeutrality = political-receipt sriLankaSpeech

sriLankaRefusal : PoliticalReceipt sriLankaGovernment widerConflict reportsRefusal
sriLankaRefusal = political-receipt sriLankaSpeech

gulfNotDena : gulfDeployment ≡ denaEpisode → ⊥
gulfNotDena ()

widerNotDena : widerConflict ≡ denaEpisode → ⊥
widerNotDena ()

-- No transport across distinct episode indices by equality.
cannotReindexGulfAsDena : gulfDeployment ≡ denaEpisode →
  PoliticalReceipt iranGovernment gulfDeployment rejectsDefensiveDistinction →
  PoliticalReceipt iranGovernment denaEpisode rejectsDefensiveDistinction
cannotReindexGulfAsDena () receipt

-- A missing Dena-specific receipt is not a receipt of absence.
data EvidenceStatus : Set where
  notAcquired acquired : EvidenceStatus

denaSpecificIranAttribution : EvidenceStatus
denaSpecificIranAttribution = notAcquired

-- Equal broad attribution, different possible episode attribution.
-- These are candidate states, not asserted historical facts.
record AttributionState : Set where
  constructor attribution-state
  field
    broadAlignmentClaim : Bool
    denaSpecificClaim : Bool
    materialDiplomaticChange : Bool

open AttributionState

broadOnly broadAndDena broadAndChange : AttributionState
broadOnly = attribution-state true false false
broadAndDena = attribution-state true true false
broadAndChange = attribution-state true false true

differentDena : denaSpecificClaim broadOnly ≡ denaSpecificClaim broadAndDena → ⊥
differentDena ()

broadCannotDetermineEpisode :
  Descent.ConsumerNonDescentWitness broadAlignmentClaim denaSpecificClaim
broadCannotDetermineEpisode =
  Descent.consumerNonDescentWitness broadOnly broadAndDena refl differentDena

differentChange : materialDiplomaticChange broadOnly ≡ materialDiplomaticChange broadAndChange → ⊥
differentChange ()

attributionCannotDetermineChange :
  Descent.ConsumerNonDescentWitness broadAlignmentClaim materialDiplomaticChange
attributionCannotDetermineChange =
  Descent.consumerNonDescentWitness broadOnly broadAndChange refl differentChange

-- Alliance capability and exercise of national refusal are separate.
record StrategicState : Set where
  constructor strategic-state
  field
    alliedCapability : Bool
    nationalRefusalAvailable : Bool

open StrategicState

capableRefusal capableWithoutRefusal : StrategicState
capableRefusal = strategic-state true true
capableWithoutRefusal = strategic-state true false

differentRefusal : nationalRefusalAvailable capableRefusal ≡
  nationalRefusalAvailable capableWithoutRefusal → ⊥
differentRefusal ()

capabilityCannotDetermineRefusal :
  Descent.ConsumerNonDescentWitness alliedCapability nationalRefusalAvailable
capabilityCannotDetermineRefusal =
  Descent.consumerNonDescentWitness capableRefusal capableWithoutRefusal refl differentRefusal

existingPublicAssociation : Public.AssociationReceipt
existingPublicAssociation = Public.canonicalAssociation

existingStrategicDependence : Strategic.StrategicDependenceObservation
existingStrategicDependence = Strategic.irisDenaPresenceCase
