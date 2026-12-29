module DASHI.Governance.IRISDenaPublicAttributionSovereigntyExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
import DASHI.Core.AttributedSourceCore as Source
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Core.ObserverFactorizedRefinementExact as Factorized
import DASHI.Governance.IRISDenaAustralianCommandStatementReceiptExact as Command
import DASHI.Governance.IRISDenaPublicRecordConsumerNonDescentExact as Duty
import DASHI.Governance.AUKUSEmbeddedAuthorityCommandNoncollapseExact as Authority

-- Publicly documented association is not a verdict on legal liability,
-- collective guilt, or the actual judgment of every audience.
-- Model coordinates are independent candidates, not asserted histories.
record ExposureState : Set where
  constructor exposure-state
  field
    embeddedAtEvent : Bool
    nonOffensivePositionPublished : Bool
    externalPublication : Bool
    audienceAttributesResponsibility : Bool
    effectiveNationalVeto : Bool
    individualLiability : Bool

open ExposureState

record PublicSurface : Set where
  constructor public-surface
  field
    embeddingVisible : Bool
    denialVisible : Bool
    externalCoverageVisible : Bool

publicObserver : ExposureState → PublicSurface
publicObserver s = public-surface
  (embeddedAtEvent s) (nonOffensivePositionPublished s) (externalPublication s)

denialObserver : ExposureState → Bool
denialObserver = nonOffensivePositionPublished

-- Exposure is the publicly documented association in external coverage.
publicAssociation : PublicSurface → Bool
publicAssociation (public-surface true _ true) = true
publicAssociation (public-surface false _ _) = false
publicAssociation (public-surface true _ false) = false

associationConsumer : ExposureState → Bool
associationConsumer s = publicAssociation (publicObserver s)

associationFactorsThroughPublic :
  Descent.FactorsThrough publicObserver associationConsumer
associationFactorsThroughPublic =
  Factorized.factorizedRefinement publicAssociation (λ s → refl)

associated : ExposureState
associated = exposure-state true true true false false false

unassociated : ExposureState
unassociated = exposure-state false true false false false false

differentAssociation : associationConsumer associated ≡
  associationConsumer unassociated → ⊥
differentAssociation ()

denialCannotEraseAssociation :
  Descent.ConsumerNonDescentWitness denialObserver associationConsumer
denialCannotEraseAssociation =
  Descent.consumerNonDescentWitness associated unassociated refl differentAssociation

denialCannotFactorAssociation :
  Descent.FactorsThrough denialObserver associationConsumer → ⊥
denialCannotFactorAssociation =
  Descent.nonDescentWitnessBlocksFactorization denialCannotEraseAssociation

-- Two possible audience responses to identical public facts.
attributingAudience : ExposureState
attributingAudience = exposure-state true true true true false false

differentAudience :
  audienceAttributesResponsibility associated ≡
  audienceAttributesResponsibility attributingAudience → ⊥
differentAudience ()

publicCannotDetermineAudience :
  Descent.ConsumerNonDescentWitness publicObserver audienceAttributesResponsibility
publicCannotDetermineAudience =
  Descent.consumerNonDescentWitness associated attributingAudience refl differentAudience

-- The same visible association can coexist with different legal outcomes.
liabilityCandidate : ExposureState
liabilityCandidate = exposure-state true true true false false true

differentLiability :
  individualLiability associated ≡ individualLiability liabilityCandidate → ⊥
differentLiability ()

associationCannotDetermineLiability :
  Descent.ConsumerNonDescentWitness publicObserver individualLiability
associationCannotDetermineLiability =
  Descent.consumerNonDescentWitness associated liabilityCandidate refl differentLiability

vetoCandidate : ExposureState
vetoCandidate = exposure-state true true true false true false

differentVeto : effectiveNationalVeto associated ≡
  effectiveNationalVeto vetoCandidate → ⊥
differentVeto ()

publicCannotDetermineVeto :
  Descent.ConsumerNonDescentWitness publicObserver effectiveNationalVeto
publicCannotDetermineVeto =
  Descent.consumerNonDescentWitness associated vetoCandidate refl differentVeto

-- Evidence receipts: media coverage establishes publication, not readership,
-- sentiment prevalence, formal diplomatic action or truth of all reported claims.
indiaCoverage : Source.AttributedSource
indiaCoverage = Source.mkNoDOISource
  "India Today" "Australian navy personnel on US submarine that sunk Iranian warship"
  "India Today" "2026-03-10"
  "https://www.indiatoday.in/world/story/iran-warship-iris-dena-sinking-us-submarine-australia-navy-2879943-2026-03-10"
  Source.newsSource
  "External publication of the Australian association; the bunk claim is superseded by the named March 21 Navy denial in the existing owner."
  Source.publicAttribution

ukCoverage : Source.AttributedSource
ukCoverage = Source.mkNoDOISource
  "Arpan Rai" "Albanese says three Australians were aboard US submarine that sank Iranian ship"
  "The Independent" "2026-03-06"
  "https://www.the-independent.com/news/world/australasia/iran-ship-us-submarine-australians-albanese-b2933241.html"
  Source.newsSource
  "External publication of Australian presence and the government's non-offensive position."
  Source.publicAttribution

usCoverage : Source.AttributedSource
usCoverage = Source.mkNoDOISource
  "Mike Yeo" "US sinking of Iranian navy ship stirs controversy in Australia, India"
  "Breaking Defense" "2026-03-06"
  "https://breakingdefense.com/2026/03/us-sinking-of-iranian-navy-ship-stirs-controversy-in-australia-india/"
  Source.newsSource
  "External publication discussing Australian association and regional political controversy."
  Source.publicAttribution

record AssociationReceipt : Set where
  constructor association-receipt
  field
    presence : Command.CommandStatementReceipt
    denial : Command.CommandStatementReceipt
    internationalPublication : Source.AttributedSource
    surface : PublicSurface
    associationVisible : publicAssociation surface ≡ true

canonicalAssociation : AssociationReceipt
canonicalAssociation = association-receipt
  Command.presenceReceipt Command.nonParticipationReceipt ukCoverage
  (public-surface true true true) refl

-- Preserve the existing operational and documentary frontiers.
exactDutyResidual : Command.OperationalResidual
exactDutyResidual = Command.exactDutyResidual

existingDutyNonDescent :
  Descent.ConsumerNonDescentWitness Duty.publicObserver Duty.exactDutyConsumer
existingDutyNonDescent = Duty.publicRecordNonDescent

embeddingAuthorityResidual : Authority.PrimaryDocumentResidual
embeddingAuthorityResidual = Authority.mouResidual
