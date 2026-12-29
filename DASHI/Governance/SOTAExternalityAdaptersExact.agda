module DASHI.Governance.SOTAExternalityAdaptersExact where

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String)

data SOTAAdapterKind : Set where
  marxianPoliticalEconomy feministEpistemology intersectionalAnalysis
  institutionalPowerAnalysis : SOTAAdapterKind

record SOTAExternalityAdapter : Set₁ where
  constructor sota-externality-adapter
  field
    adapterKind : SOTAAdapterKind
    sourceOwner : String
    sourceModule : String
    formalOwner : String
    sourceContribution : String
    boundary : String
    sourceClaimIsDashiTheorem : Bool
    sourceClaimIsDashiTheoremIsFalse :
      sourceClaimIsDashiTheorem ≡ false

open SOTAExternalityAdapter public

marxAdapter : SOTAExternalityAdapter
marxAdapter = sota-externality-adapter
  marxianPoliticalEconomy
  "Marx / Marxian political-economy source owners"
  "DASHI.Economics.MarxCapitalAIInfrastructureCrossPollinationExact"
  "DASHI"
  "capital, labour, infrastructure, value and financing relations"
  "The Marxian source tradition is not reduced to DASHI's differential or financing formalism."
  false refl

feministAdapter : SOTAExternalityAdapter
feministAdapter = sota-externality-adapter
  feministEpistemology
  "Longino, Dotson, Medina, Tuana, Pohlhaus, Anderson and feminist epistemology source owners"
  "DASHI.Culture.CohnInstitutionalFeministTwoEyedCrossPollinationExact"
  "DASHI"
  "situated knowledge, standpoint, epistemic exclusion, recharting and authority"
  "DASHI's non-factorisation and subject-position objects are translations, not source-authored theorems."
  false refl

intersectionalAdapter : SOTAExternalityAdapter
intersectionalAdapter = sota-externality-adapter
  intersectionalAnalysis
  "Kimberlé Crenshaw and intersectionality source owners"
  "DASHI.Core.IntersectionalNonFactorability"
  "DASHI"
  "single-axis collapse, structural intersection and situated non-factorability"
  "The factorisation theorem is DASHI mathematics motivated by, not attributed as, Crenshaw's theorem."
  false refl

institutionalPowerAdapter : SOTAExternalityAdapter
institutionalPowerAdapter = sota-externality-adapter
  institutionalPowerAnalysis
  "Stigler, Beer and political-economy / governance source owners"
  "DASHI.Philosophy.PowerAndGrammar; DASHI.Governance.KnowledgeCaptureSecondThirdOrder20261101Exact"
  "DASHI"
  "claim grammar, evidence legibility, capture and second-/third-order institutional effects"
  "Power analysis remains source- and mechanism-specific; no generic capture claim is inferred from formalisation alone."
  false refl

sotaExternalityAdapters : List SOTAExternalityAdapter
sotaExternalityAdapters =
  marxAdapter ∷ feministAdapter ∷ intersectionalAdapter
  ∷ institutionalPowerAdapter ∷ []

sotaAdapterAttributionBoundary : String
sotaAdapterAttributionBoundary =
  "SOTA source traditions supply attributed conceptual coordinates; DASHI supplies the adapter and formal boundary. No source is credited with the Agda object."
