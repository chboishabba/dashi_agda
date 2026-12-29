module DASHI.Governance.IndigenousCountryExternalityAdapterExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String)

import DASHI.Governance.IndigenousAuthorityEnvelopeExact as Authority
import DASHI.Culture.IndigenousKnowledgeStoryTwoEyedSeeingBidiExact as Story
import DASHI.Culture.KimmererTwoEyedSeeingInterpretationBoundaryExact as TwoEyed
import DASHI.Environment.LESCountryExternalityRealisationExact as Country

data CountryExternalityCoordinate : Set where
  countryRelation custodialAuthority provenance protocol permission reciprocity
    benefitReturn intergenerationalContinuity ecologicalContinuity materialLivelihood
    collectiveDecisionAuthority : CountryExternalityCoordinate

record CountryExternalityReceipt : Set₁ where
  constructor country-externality-receipt
  field
    coordinate : CountryExternalityCoordinate
    sourceOwner : String
    formalOwner : String
    sourceRole : String
    boundary : String

open CountryExternalityReceipt public

countryExternalityCoordinates : List CountryExternalityReceipt
countryExternalityCoordinates =
  country-externality-receipt countryRelation
    "Country / Indigenous knowledge source owners"
    "DASHI.Governance.IndigenousCountryExternalityAdapterExact"
    "source-bounded Country relation"
    "Country is not reduced to location, property, resource or monetary asset."
  ∷ country-externality-receipt custodialAuthority
    "Indigenous custodianship and authority source owners"
    "DASHI.Governance.IndigenousAuthorityEnvelopeExact"
    "custodial authority"
    "External description, institutional publication and attribution do not create originating authority."
  ∷ country-externality-receipt provenance
    "Two-Eyed Seeing / story / provenance source owners"
    "DASHI.Culture.IndigenousKnowledgeStoryTwoEyedSeeingBidiExact"
    "knowledge carrier and provenance"
    "A proposition or shared observation does not recover its knowledge history."
  ∷ country-externality-receipt protocol
    "CARE / OCAP / Local Contexts source owners"
    "DASHI.Governance.IndigenousAuthorityEnvelopeExact"
    "protocol and governance"
    "Publication does not imply open reuse or permission to reinterpret."
  ∷ country-externality-receipt permission
    "community permission source owners"
    "DASHI.Governance.IndigenousAuthorityEnvelopeExact"
    "permission distinct from provenance"
    "Correct attribution does not prove consent for extraction, training or reuse."
  ∷ country-externality-receipt reciprocity
    "reciprocity / braiding source owners"
    "DASHI.Reasoning.TrialecticBraidedTwoEyedCoordinationExact"
    "reciprocal relation"
    "Coordination does not require epistemic fusion and does not erase distinct obligations."
  ∷ country-externality-receipt benefitReturn
    "benefit-sharing source owners"
    "DASHI.IndigenousKnowledgeTwoEyedValidation"
    "benefit return"
    "Scientific result does not recover benefit-sharing status."
  ∷ country-externality-receipt intergenerationalContinuity
    "Country and intergenerational planning source owners"
    "DASHI.Environment.LESCountryExternalityRealisationExact"
    "intergenerational continuity"
    "Short-horizon revenue or output cannot stand in for intergenerational continuity."
  ∷ country-externality-receipt ecologicalContinuity
    "Country ecological relation source owners"
    "DASHI.Environment.LESCountryExternalityRealisationExact"
    "ecological continuity"
    "Ecological coordinates cannot be collapsed into a single monetary observer."
  ∷ country-externality-receipt materialLivelihood
    "Country livelihood source owners"
    "DASHI.Environment.LESCountryExternalityRealisationExact"
    "material livelihood"
    "Material livelihood is one coordinate among relational, cultural and authority coordinates."
  ∷ country-externality-receipt collectiveDecisionAuthority
    "Country/community authority source owners"
    "DASHI.Wikimedia.IbrahimCountryCommunityKnowledgeAuthorityBridgeExact"
    "collective authority"
    "State recognition, institutional power and community authority remain distinct."
  ∷ []

countryAdapterRetainsAuthorityEnvelope : Authority.AuthorityEnvelope
countryAdapterRetainsAuthorityEnvelope = Authority.communityResearchEnvelope

countryAdapterRetainsTwoEyedBoundary : TwoEyed.KimmererTwoEyedSeeingBoundary
countryAdapterRetainsTwoEyedBoundary = TwoEyed.canonicalKimmererTwoEyedSeeingBoundary

countryAdapterDoesNotFlattenCountry : Bool
countryAdapterDoesNotFlattenCountry = true

countryAdapterDoesNotFlattenCountryIsTrue :
  countryAdapterDoesNotFlattenCountry ≡ true
countryAdapterDoesNotFlattenCountryIsTrue = refl

countryAdapterFormalOwnerIsNotSourceOwner : String
countryAdapterFormalOwnerIsNotSourceOwner =
  "DASHI formalises the adapter; Indigenous/Country source owners retain source authority and authorship."

countryAdapterBoundary : String
countryAdapterBoundary =
  "No universal Indigenous ontology is asserted. Source-specific authority, permission, protocol, Country relation and benefit return require their own attributed receipts."
