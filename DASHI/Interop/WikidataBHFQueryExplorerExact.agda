module DASHI.Interop.WikidataBHFQueryExplorerExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Interop.OntoCleanBHFGeometricCorrespondenceExact
import DASHI.Interop.ReviewFixturesGenerated

data BHFSlot : Set where
  constitution agencyHistory roleFrame unresolved outOfScope : BHFSlot

data WikidataProperty : Set where
  P279 P366 P1435 otherProperty : WikidataProperty

data ParentKind : Set where
  physicalParent provenanceParent roleParent abstractParent unknownParent : ParentKind

record WikidataEdge : Set where
  constructor wikidata-edge
  field
    itemId : String
    property : WikidataProperty
    valueId : String
    parentKind : ParentKind
    sourceRow : Nat

record BHFClassification : Set where
  constructor bhf-classification
  field
    slot : BHFSlot
    actionLabel : String
    proposalOnly : Bool
    proposalOnlyIsTrue : proposalOnly ≡ true

classifyParent : ParentKind → BHFSlot
classifyParent physicalParent = constitution
classifyParent provenanceParent = agencyHistory
classifyParent roleParent = roleFrame
classifyParent abstractParent = outOfScope
classifyParent unknownParent = unresolved

classifyEdge : WikidataEdge → BHFClassification
classifyEdge e with property e | parentKind e
... | P279 | physicalParent = bhf-classification constitution "retain P279" true refl
... | P279 | provenanceParent = bhf-classification agencyHistory "hold P279 for provenance review" true refl
... | P279 | roleParent = bhf-classification roleFrame "candidate P366 projection" true refl
... | P279 | abstractParent = bhf-classification outOfScope "exclude from physical pilot" true refl
... | P279 | unknownParent = bhf-classification unresolved "hold for review" true refl
... | P366 | _ = bhf-classification roleFrame "retain P366 role/use" true refl
... | P1435 | _ = bhf-classification agencyHistory "retain provenance evidence" true refl
... | otherProperty | _ = bhf-classification unresolved "unclassified property" true refl

record RepairProposal : Set where
  constructor repair-proposal
  field
    edge : WikidataEdge
    classification : BHFClassification
    editsEnabled : Bool
    editsEnabledIsFalse : editsEnabled ≡ false

proposalFor : WikidataEdge → RepairProposal
proposalFor e = repair-proposal e (classifyEdge e) false refl

record WikidataQueryReceipt : Set where
  constructor wikidata-query-receipt
  field
    endpoint queryText responseFormat pinnedRevisionOrDate resultHash : String
    readOnly : Bool
    readOnlyIsTrue : readOnly ≡ true

canonicalReceipt : WikidataQueryReceipt
canonicalReceipt = wikidata-query-receipt
  "https://query.wikidata.org/sparql"
  "SELECT ?item ?itemLabel ?prop ?value ?valueLabel WHERE { ... }"
  "application/sparql-results+json"
  "runtime response; pin exported CSV hash for reproducibility"
  "computed by browser export"
  true refl


record ReviewArtifact : Set where
  constructor review-artifact
  field
    artifactName : String
    sourceBlobSha : String
    rowCount : Nat
    queryKind : String
    policyName : String
    everyRowProposalOnly : Bool
    everyRowProposalOnlyIsTrue : everyRowProposalOnly ≡ true

review5 : ReviewArtifact
review5 = review-artifact
  "wikidata-bhf-review-5.json"
  "11e9c1f762e26edf10ea3e997c1281d48b2b8818"
  100
  "multi-parent P279 edge batch"
  "residual bias"
  true refl

review6 : ReviewArtifact
review6 = review-artifact
  "wikidata-bhf-review-6.json"
  "43286c6f580b40be7b1527ae2620764d9b98577d"
  100
  "P366 use edges without P279 parents"
  "residual bias"
  true refl

record ReviewBatchManifest : Set where
  constructor review-batch-manifest
  field
    firstBatch : ReviewArtifact
    secondBatch : ReviewArtifact
    browserReadsCommittedArtifacts : Bool
    browserReadsCommittedArtifactsIsFalse : browserReadsCommittedArtifacts ≡ false
    editsRemainDisabled : Bool
    editsRemainDisabledIsFalse : editsRemainDisabled ≡ false

canonicalReviewBatchManifest : ReviewBatchManifest
canonicalReviewBatchManifest = review-batch-manifest
  review5 review6 false refl false refl
