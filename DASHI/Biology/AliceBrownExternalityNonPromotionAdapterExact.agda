module DASHI.Biology.AliceBrownExternalityNonPromotionAdapterExact where

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownCorpusLoom as Loom
import DASHI.Biology.AliceBrownSourceStructuralCrosswalkExact as Structure
import DASHI.Governance.ExternalityFormalisationCoreExact as Core
import DASHI.Governance.IndigenousCountryExternalityAdapterExact as Country
import DASHI.Governance.SOTAExternalityAdaptersExact as SOTA

record AliceExternalitySurface : Set₁ where
  constructor alice-externality-surface
  field
    sourceFibre : String
    mechanism : Core.ExternalityMechanism
    affectedParty : String
    beneficiary : String
    burdenBearer : String
    authorityHolder : String
    adapter : String
    evidenceStatus : Core.EvidenceStatus
    boundary : String

open AliceExternalitySurface public

aliceOnlineEngagementExternality : AliceExternalitySurface
aliceOnlineEngagementExternality = alice-externality-surface
  "online engagement / OEF / AI feedback"
  Core.classification
  "students and educators"
  "institutions and platform providers"
  "students, educators and data subjects"
  "institution / platform / model owner"
  "neutral externality core; SOTA adapters"
  Core.formalCandidate
  "Engagement classification may support retrieval while displacing student meaning or creating surveillance and labour burdens."

aliceStudentVoiceExternality : AliceExternalitySurface
aliceStudentVoiceExternality = alice-externality-surface
  "student voice / epistemic agency"
  Core.formalisation
  "students and participants"
  "researchers and institutions"
  "participants whose meanings are formalised"
  "researcher / institution / formaliser"
  "Indigenous Country adapter where custodial/community knowledge is implicated; feminist/intersectional adapters remain separate"
  Core.formalCandidate
  "Formal availability, feedback or consultation does not guarantee effective agency, authority or refusal."

aliceFamilyCountryExternality : AliceExternalitySurface
aliceFamilyCountryExternality = alice-externality-surface
  "family / early childhood / active play / ecology of data"
  Core.extraction
  "children, families, communities and Country relations"
  "researchers, institutions and downstream users"
  "children, families, communities and ecological systems"
  "custodians / families / institutions / state"
  "Indigenous Country adapter; source-specific authority and permission required"
  Core.formalCandidate
  "Family and child evidence cannot be detached from place, relation, authority and intergenerational continuity."

alicePedagogyExternality : AliceExternalitySurface
alicePedagogyExternality = alice-externality-surface
  "pedagogy / institutional change / SoTL"
  Core.standardisation
  "students and educators"
  "institutions and professional systems"
  "students, educators and dissenting or marginalised participants"
  "institution / standards body"
  "feminist/intersectional/institutional-power adapters"
  Core.formalCandidate
  "A framework can expand access while also standardising, excluding or lowering the visibility of dissent."

aliceResourceExternality : AliceExternalitySurface
aliceResourceExternality = alice-externality-surface
  "guides / tools / reports / public scholarship"
  Core.institutionalisation
  "learners, families and practitioners"
  "resource owners and adopting institutions"
  "users, workers and affected communities"
  "institution / funder / sector"
  "political-economy and distributional externality adapters"
  Core.formalCandidate
  "Translation can distribute capability or shift unpaid implementation and risk onto practitioners."

aliceCorpusExternalitySurfaces : List AliceExternalitySurface
aliceCorpusExternalitySurfaces =
  aliceOnlineEngagementExternality
  ∷ aliceStudentVoiceExternality
  ∷ aliceFamilyCountryExternality
  ∷ alicePedagogyExternality
  ∷ aliceResourceExternality
  ∷ []

aliceCanonicalLoom : Loom.AliceBrownCorpusLoom
aliceCanonicalLoom = Loom.canonicalAliceBrownCorpusLoom

aliceStructureCount : Nat
aliceStructureCount = Structure.sourceStructuralReceiptCount

aliceStructureCountIs93 : aliceStructureCount ≡ 93
aliceStructureCountIs93 = refl

indigenousCoordinates : List Country.CountryExternalityReceipt
indigenousCoordinates = Country.countryExternalityCoordinates

sotaAdapters : List SOTA.SOTAExternalityAdapter
sotaAdapters = SOTA.sotaExternalityAdapters

promotionDimensionsPresent : Bool
promotionDimensionsPresent = false

promotionDimensionsPresentIsFalse :
  promotionDimensionsPresent ≡ false
promotionDimensionsPresentIsFalse = refl

aliceExternalityBoundary : String
aliceExternalityBoundary =
  "This adapter connects Alice source fibres to externality mechanisms without making promotion claims, transferring source authority, or asserting that Alice's sources authored the generic or adapter mathematics."
