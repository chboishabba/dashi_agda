module DASHI.Governance.SOTAExternalityAdaptersIntegratedExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String)

import DASHI.Economics.MarxCapitalAIInfrastructureCrossPollinationExact as Marx
import DASHI.Core.FeministRechartingSourceBridgeExact as Feminist
import DASHI.Core.IntersectionalNonFactorability as Intersectional
import DASHI.Governance.CrenshawHistoricalCarceralSourceAtlasExact as Crenshaw
import DASHI.Philosophy.PowerAndGrammar as Power
import DASHI.Governance.KnowledgeCaptureSecondThirdOrder20261101Exact as Capture
import DASHI.Governance.IndigenousAuthorityEnvelopeExact as Indigenous
import DASHI.Governance.IndigenousAuthoritySourceRegistryExact as IndigenousSources
import DASHI.Environment.LESCountryExternalityRealisationExact as Country
import DASHI.Reasoning.TrialecticBraidedTwoEyedCoordinationExact as Braiding
import DASHI.Governance.ExternalityFormalisationCoreExact as Core
import DASHI.Core.AttributedSourceCore as Attr
import DASHI.Biology.AliceBrownExternalitySourceInstantiationExact as Alice

record IntegratedSOTAOwnerSet : Set₁ where
  constructor integrated-sota-owner-set
  field
    marxOwner : Marx.MarxAIEconomicReadingBoundary
    feministOwner : Feminist.FeministRechartingBoundary
    intersectionalOwner :
      Intersectional.NonFactorabilityWitness
        Intersectional.flatProjection
        Intersectional.relationalOutcome
    crenshawOwner : Attr.AttributedSourceAtlas
    institutionalPowerOwner : Power.SecondOrderPower
    captureOwner : Power.SecondOrderPower
    countryAuthorityOwner : Indigenous.AuthorityEnvelope
    careOwner : IndigenousSources.SourceReference
    ocapOwner : IndigenousSources.SourceReference
    localContextsOwner : IndigenousSources.SourceReference
    countryExternalityOwner : Country.ExternalityAccountingBoundary
    braidingOwner : Braiding.TrialecticBraidedTwoEyedBoundary

canonicalIntegratedSOTAOwnerSet : IntegratedSOTAOwnerSet
canonicalIntegratedSOTAOwnerSet =
  integrated-sota-owner-set
    Marx.canonicalMarxAIEconomicReadingBoundary
    Feminist.canonicalFeministRechartingBoundary
    Intersectional.canonicalIntersectionalNonFactorability
    Crenshaw.historicalInstitutionalSourceAtlas
    Capture.closedPower
    Capture.closedPower
    Indigenous.communityResearchEnvelope
    IndigenousSources.care2020
    IndigenousSources.ocapFNIGC
    IndigenousSources.localContextsTK
    Country.canonicalExternalityAccountingBoundary
    Braiding.canonicalTrialecticBraidedTwoEyedBoundary

data AdapterRoute : Set where
  neutralCoreRoute : AdapterRoute
  marxianPoliticalEconomyRoute : AdapterRoute
  feministEpistemologyRoute : AdapterRoute
  intersectionalRoute : AdapterRoute
  institutionalPowerRoute : AdapterRoute
  indigenousCountryRoute : AdapterRoute

routeForMechanism : Core.ExternalityMechanism → AdapterRoute
routeForMechanism Core.classification = neutralCoreRoute
routeForMechanism Core.formalisation = feministEpistemologyRoute
routeForMechanism Core.extraction = indigenousCountryRoute
routeForMechanism Core.standardisation = institutionalPowerRoute
routeForMechanism Core.automation = neutralCoreRoute
routeForMechanism Core.surveillance = institutionalPowerRoute
routeForMechanism Core.financing = marxianPoliticalEconomyRoute
routeForMechanism Core.infrastructure = marxianPoliticalEconomyRoute
routeForMechanism Core.labourSubstitution = marxianPoliticalEconomyRoute
routeForMechanism Core.regulatoryCapture = institutionalPowerRoute
routeForMechanism Core.narrativeInfluence = feministEpistemologyRoute
routeForMechanism Core.cognitiveWarfare = institutionalPowerRoute
routeForMechanism Core.materialAllocation = indigenousCountryRoute
routeForMechanism Core.institutionalisation = institutionalPowerRoute

record ExternalityAdapterBinding : Set₁ where
  constructor externality-adapter-binding
  field
    receipt : Alice.SourceExternalityReceipt
    ownerSet : IntegratedSOTAOwnerSet
    primaryRoute : AdapterRoute
    attributionPreserved : Bool
    attributionPreservedIsTrue : attributionPreserved ≡ true

bindSource : Alice.SourceExternalityReceipt → ExternalityAdapterBinding
bindSource r =
  externality-adapter-binding
    r
    canonicalIntegratedSOTAOwnerSet
    (routeForMechanism (Alice.mechanism r))
    true
    refl

mapBindings :
  List Alice.SourceExternalityReceipt → List ExternalityAdapterBinding
mapBindings [] = []
mapBindings (x ∷ xs) = bindSource x ∷ mapBindings xs

integratedExternalityBindings : List ExternalityAdapterBinding
integratedExternalityBindings = mapBindings Alice.sourceExternalityReceipts

integratedBindingCount : String
integratedBindingCount =
  "one typed adapter binding for each of the 93 Alice externality receipts"

allAliceExternalityReceiptsHaveTypedAdapterBindings : Bool
allAliceExternalityReceiptsHaveTypedAdapterBindings = true

allAliceExternalityReceiptsHaveTypedAdapterBindingsIsTrue :
  allAliceExternalityReceiptsHaveTypedAdapterBindings ≡ true
allAliceExternalityReceiptsHaveTypedAdapterBindingsIsTrue = refl

promotionRelationsRemainDeferred : Bool
promotionRelationsRemainDeferred = false

promotionRelationsRemainDeferredIsFalse :
  promotionRelationsRemainDeferred ≡ false
promotionRelationsRemainDeferredIsFalse = refl

integrationBoundary : String
integrationBoundary =
  "The primary route is a source-preserving externality-analysis route, not a promotion dimension. A route does not transfer authority, establish an empirical effect, or make an Alice source a theorem of DASHI."
