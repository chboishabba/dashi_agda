module DASHI.Biology.AliceBrownBibliographicReconciliationExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownUnderReviewInventoryGapExact as Gap
import DASHI.Biology.AliceBrownUnderReviewIdentifiedExact as Named
import DASHI.Biology.EducationCorpusSourceRegistry as Registry

------------------------------------------------------------------------
-- BIBLIOGRAPHIC RECONCILIATION
--
-- The CV says eight papers are under review: six named entries and two
-- unidentified entries.  Named does not mean published, and a possible
-- version overlap does not create a second paper.  The reconciliation
-- records the identity decision without inventing DOI, venue or outcome
-- metadata.
------------------------------------------------------------------------

data ReconciliationStatus : Set where
  namedReviewIdentity : ReconciliationStatus
  possibleVersionOverlap : ReconciliationStatus
  unidentifiedCVEntry : ReconciliationStatus

record ReconciliationReceipt : Set₁ where
  constructor reconciliation-receipt
  field
    sourceKey : String
    suppliedTitle : String
    status : ReconciliationStatus
    canonicalCandidate : String
    identityBoundary : String
    duplicateBoundary : String
    promotionBoundary : String

open ReconciliationReceipt public

wideningDoorsReconciliation : ReconciliationReceipt
wideningDoorsReconciliation =
  reconciliation-receipt
    "under-review-widening-doors-he"
    "Widening the doors in HE – Implications to online student engagement and teaching"
    namedReviewIdentity
    "No accepted-publication or DOI candidate is supplied by the CV record."
    "Named CV title and author list retained; no publication identity is invented."
    "No duplicate decision can be made without a later source/version receipt."
    "Review-stage title is not an accepted output, effect estimate or promotion result."

fiveCsFormulaReconciliation : ReconciliationReceipt
fiveCsFormulaReconciliation =
  reconciliation-receipt
    "under-review-five-cs-formula"
    "The 5C's Formula for Enabling and Explicating Scholarship Research in Higher Education"
    namedReviewIdentity
    "No accepted-publication or DOI candidate is supplied by the CV record."
    "Named CV title and author list retained as a review-stage work identity."
    "Related webinar/public-scholarship records are not collapsed without a lineage receipt."
    "Framework proposal is not treated as an evaluated intervention or accepted publication."

onlineEngagementFrameworkReconciliation : ReconciliationReceipt
onlineEngagementFrameworkReconciliation =
  reconciliation-receipt
    "under-review-online-engagement-framework"
    "An online engagement framework for higher education: Putting theory into practice"
    namedReviewIdentity
    "No accepted-publication or DOI candidate is supplied by the CV record."
    "Named review-stage source retained separately from the 2018 OEF publication fibre."
    "Shared topic and author overlap do not prove same-work identity."
    "No new effect, DOI or accepted-publication claim is generated."

onlineStrategiesReconciliation : ReconciliationReceipt
onlineStrategiesReconciliation =
  reconciliation-receipt
    "under-review-online-strategies-instructors"
    "Online strategies instructors employ to support and enhance student engagement and learning in higher education"
    possibleVersionOverlap
    "online-strategies-instructors-2026"
    "The CV names a review-stage manifestation whose title/authors/venue align with the refereed-article source key."
    "It is one possible version lineage, not a second independent output; publication status remains source-specific."
    "No additional study, sample, effect or promotion claim is created by the review-stage manifestation."

humourReconciliation : ReconciliationReceipt
humourReconciliation =
  reconciliation-receipt
    "under-review-humour-online-engagement"
    "Key considerations for incorporating humour as a strategy to support student online learning and engagement in higher education: An emerging framework"
    possibleVersionOverlap
    "online-humour-engagement-framework-2025 -> online-humour-engagement-framework-2026-olj-5276"
    "The review-stage title is reconciled to the existing humour source/version family with its published DOI-owned manifestation."
    "The HERDSA/conference/draft/published manifestations remain one work family unless a distinct-study receipt appears."
    "No extra empirical study or effect is counted from the review-stage record."

eLearningModelReconciliation : ReconciliationReceipt
eLearningModelReconciliation =
  reconciliation-receipt
    "under-review-elearning-model-early-childhood"
    "An eLearning model for early childhood in years prior to school"
    namedReviewIdentity
    "No accepted-publication or DOI candidate is supplied by the CV record."
    "Named CV title and author list retained as a distinct review-stage identity."
    "No related source is collapsed by topic similarity."
    "Model proposal is not treated as an implementation or child-outcome evaluation."

unidentifiedReviewSeven : ReconciliationReceipt
unidentifiedReviewSeven =
  reconciliation-receipt
    "under-review-unidentified-07"
    "CV summary: under-review paper 7 (title not supplied)"
    unidentifiedCVEntry
    "No source identity supplied."
    "The unidentified row is retained as a count-bearing CV entry only."
    "No title, author, DOI, venue or duplicate relation is invented."
    "Cannot enter source-specific corpus or promotion crosswalk."

unidentifiedReviewEight : ReconciliationReceipt
unidentifiedReviewEight =
  reconciliation-receipt
    "under-review-unidentified-08"
    "CV summary: under-review paper 8 (title not supplied)"
    unidentifiedCVEntry
    "No source identity supplied."
    "The unidentified row is retained as a count-bearing CV entry only."
    "No title, author, DOI, venue or duplicate relation is invented."
    "Cannot enter source-specific corpus or promotion crosswalk."

underReviewReconciliations : List ReconciliationReceipt
underReviewReconciliations =
  wideningDoorsReconciliation
  ∷ fiveCsFormulaReconciliation
  ∷ onlineEngagementFrameworkReconciliation
  ∷ onlineStrategiesReconciliation
  ∷ humourReconciliation
  ∷ eLearningModelReconciliation
  ∷ unidentifiedReviewSeven
  ∷ unidentifiedReviewEight
  ∷ []

reconciliationCount : Nat
reconciliationCount = 8

reconciliationCountIsEight : reconciliationCount ≡ 8
reconciliationCountIsEight = refl

namedReconciliationCount : Nat
namedReconciliationCount = 6

namedReconciliationCountIsSix : namedReconciliationCount ≡ 6
namedReconciliationCountIsSix = refl

unidentifiedReconciliationCount : Nat
unidentifiedReconciliationCount = 2

unidentifiedReconciliationCountIsTwo :
  unidentifiedReconciliationCount ≡ 2
unidentifiedReconciliationCountIsTwo = refl

possibleVersionOverlapReconciliationCount : Nat
possibleVersionOverlapReconciliationCount = 2

possibleVersionOverlapReconciliationCountIsTwo :
  possibleVersionOverlapReconciliationCount ≡ 2
possibleVersionOverlapReconciliationCountIsTwo = refl


------------------------------------------------------------------------
-- CV identity-resolution check.
--
-- The supplied CV was re-read for the two aggregate-only rows. It states
-- eight under-review papers and names six; it supplies no title, authors,
-- venue or DOI for the remaining two. They therefore cannot be resolved
-- from the CV alone.
------------------------------------------------------------------------

suppliedCVNamedUnderReviewCount : Nat
suppliedCVNamedUnderReviewCount = 6

suppliedCVUnidentifiedUnderReviewCount : Nat
suppliedCVUnidentifiedUnderReviewCount = 2

suppliedCVContainsNoIdentityForUnidentifiedRows : Bool
suppliedCVContainsNoIdentityForUnidentifiedRows = true

suppliedCVContainsNoIdentityForUnidentifiedRowsIsTrue :
  suppliedCVContainsNoIdentityForUnidentifiedRows ≡ true
suppliedCVContainsNoIdentityForUnidentifiedRowsIsTrue = refl

unidentifiedRowsRemainUnresolvedFromSuppliedCV : Bool
unidentifiedRowsRemainUnresolvedFromSuppliedCV = true

unidentifiedRowsRemainUnresolvedFromSuppliedCVIsTrue :
  unidentifiedRowsRemainUnresolvedFromSuppliedCV ≡ true
unidentifiedRowsRemainUnresolvedFromSuppliedCVIsTrue = refl

cvIdentityResolutionBoundary : String
cvIdentityResolutionBoundary =
  "The supplied CV permits reconciliation of six named under-review entries and confirms two aggregate-only entries, but it does not identify the latter. Resolving those two requires another source artifact, such as a manuscript title page, submission record, reviewer correspondence or later CV version; no identity is invented here."

bibliographicReconciliationBoundary : String
bibliographicReconciliationBoundary =
  "All eight CV under-review entries now have explicit reconciliation receipts. Six have named review-stage identities; two remain deliberately unidentified because the supplied CV summary gives no title or authors. Two named records have possible version overlap and are not counted as independent works. No DOI, publication decision, sample, effect or promotion relation is invented. The two aggregate-only rows remain unresolved from the supplied CV."
