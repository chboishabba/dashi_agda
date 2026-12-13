module DASHI.Education.StudyCitationFibreReentryExact where

-- Johl Brown / DASHI, 2026-12-13. User's recursive document fibre proposal.
-- Reuse canonical SLR manifestation/revision/span/observation and reducer,
-- StudyWorldScope, PNF obligation, and dependency closure. No parallel parser,
-- authority graph or evidence ontology. Structural donors: Wiki investigative
-- claim lineage, JMD world reconciliation, recursive legal-follow. See roadmap
-- for exact source attribution and native-owner references.
-- Greenberg 2009, BMJ 339:b2680, DOI 10.1136/bmj.b2680, is a
-- claim-specific citation-network precedent, not a proof of this adapter.
-- AERO 2023 and Martin & Evans 2018 provide application calibration, not
-- new reviewed evidence or an asserted citation mismatch.

open import DASHI.Core.Prelude
import DASHI.Core.AttributedSourceCore as Attr
import DASHI.Interop.SLRCanonicalEvidenceSubstrateExact as E
import DASHI.Interop.SLRSharedEvidenceReducerExact as Reducer
import DASHI.Education.DigitalESDOpenAxisStudyPartWorldExact as W
import DASHI.Education.DigitalESDSLRSourceReviewBridgeExact as SLR
import DASHI.Reasoning.PredicateNormalFormEvidenceAuditExact as PNF
import DASHI.Reasoning.EvidenceDesignAdmissibilityExact as Design
import DASHI.Core.AffectedDependencyClosureExact as Dep
import DASHI.Core.ConsumerDescentMinimalObserverExact as D

-- A request is addressed to an existing study and one of its actual parts.
-- Part identifiers are scoped by Study; a paper need not have IMRaD headings.
-- The source reference equality is a registry weld, not authentication.
record PartPull (scope : W.StudyWorldScope)
    (s : W.Study scope) (p : W.Part scope s) : Set where
  constructor partPull
  field
    manifestation : E.EvidenceManifestation
    registryWeld : E.manifestationSourceRef manifestation ≡ W.studyReference scope s
    revision : E.EvidenceSourceRevision
    revisionWeld : E.revisionSourceRevisionRef revision ≡ E.manifestationSourceRevisionRef manifestation
    manifestationWeld : E.revisionManifestationRef revision ≡ E.manifestationRef manifestation
    digestWeld : E.revisionContentDigestRef revision ≡ E.manifestationContentDigestRef manifestation
    request : E.PublicParserLazySpanRequest
    requestRevisionWeld : E.requestSourceRevisionRef request ≡ E.revisionSourceRevisionRef revision
open PartPull public

spanOf : ∀ {scope s p} → PartPull scope s p → E.EvidenceSpan
spanOf pull = Reducer.materializedSpan
  (Reducer.sharedReducerMaterializeLazySpan (request pull))

spanRevisionExact : ∀ {scope s p} (pull : PartPull scope s p) →
  E.spanSourceRevisionRef (spanOf pull) ≡ E.revisionSourceRevisionRef (revision pull)
spanRevisionExact pull = trans
  (Reducer.retainedSourceRevision (Reducer.sharedReducerMaterializeLazySpan (request pull)))
  (requestRevisionWeld pull)

-- Revision equality by itself cannot establish occurrence containment.
-- Text offsets are Unicode scalar positions in one pinned canonical text;
-- structured providers must first supply an exact canonical range mapping.
record TextSpanContains (outer inner : E.EvidenceSpan) : Set where
  constructor textSpanContains
  field
    outerStart outerEnd innerStart innerEnd : Nat
    outerRange : E.spanKind outer ≡ E.textRange outerStart outerEnd
    innerRange : E.spanKind inner ≡ E.textRange innerStart innerEnd
    sameRevision : E.spanSourceRevisionRef outer ≡ E.spanSourceRevisionRef inner
    startsInside : outerStart ≤ innerStart
    nonemptyInner : innerStart < innerEnd
    endsInside : innerEnd ≤ outerEnd
open TextSpanContains public

containsCompose : ∀ {a b c} → TextSpanContains a b → TextSpanContains b c →
  TextSpanContains a c
containsCompose ab bc = textSpanContains
  (outerStart ab) (outerEnd ab) (innerStart bc) (innerEnd bc)
  (outerRange ab) (innerRange bc) (trans (sameRevision ab) (sameRevision bc))
  (≤-trans (startsInside ab) (subst (λ k → k ≤ innerStart bc) (sym startEqual) (startsInside bc)))
  (nonemptyInner bc)
  (≤-trans (endsInside bc) (subst (λ k → k ≤ outerEnd ab) endEqual (endsInside ab)))
  where
  startOf : E.EvidenceSpanKind → Nat
  startOf (E.textRange a b) = a
  startOf _ = zero
  endOf : E.EvidenceSpanKind → Nat
  endOf (E.textRange a b) = b
  endOf _ = zero
  middleEqual : E.textRange (innerStart ab) (innerEnd ab) ≡
    E.textRange (outerStart bc) (outerEnd bc)
  middleEqual = trans (sym (innerRange ab)) (outerRange bc)
  startEqual : innerStart ab ≡ outerStart bc
  startEqual = cong startOf middleEqual
  endEqual : innerEnd ab ≡ outerEnd bc
  endEqual = cong endOf middleEqual

-- One body occurrence and one reference-list occurrence, with an exact
-- citing revision; the target work identity is not a claim-support receipt.
record CitationUse (scope : W.StudyWorldScope) : Set where
  constructor citationUse
  field
    citingStudy : W.Study scope
    citingPart : W.Part scope citingStudy
    referencePart : W.Part scope citingStudy
    statementPull : PartPull scope citingStudy citingPart
    referencePull : PartPull scope citingStudy referencePart
    sameCitingRevision : revision statementPull ≡ revision referencePull
    occurrencePull : PartPull scope citingStudy citingPart
    occurrenceRevision : revision occurrencePull ≡ revision statementPull
    groupPull : PartPull scope citingStudy citingPart
    groupInsideStatement : TextSpanContains (spanOf statementPull) (spanOf groupPull)
    markerInsideGroup : TextSpanContains (spanOf groupPull) (spanOf occurrencePull)
    citationOccurrence : String
    statement : PNF.PredicateNormalAssertion
    obligation : PNF.AssertionObligation
    obligationWeld : PNF.parentAssertion obligation ≡ PNF.assertionKey statement
    referencedStudy : W.Study scope
open CitationUse public

targetAttribution : ∀ {scope} → CitationUse scope → Attr.AttributedSource
targetAttribution {scope} use = W.studySource scope (referencedStudy use)

-- Resolution and passage selection are explicit, separately reviewed
-- application predicates. A DOI and a nearby reference do not select a
-- proposition automatically. No assumption that every citation supports.
record TargetReentry {scope : W.StudyWorldScope} (use : CitationUse scope)
    (Resolves : CitationUse scope → E.EvidenceManifestation → Set)
    (Locates : E.EvidenceSpan → PNF.PredicateNormalAssertion → Set) : Set where
  constructor targetReentry
  field
    targetPart : W.Part scope (referencedStudy use)
    target : PartPull scope (referencedStudy use) targetPart
    -- Resolves must check the exact citing occurrence, reference entry,
    -- intended link and target identity. The typed request alone is not that check.
    resolves : Resolves use (manifestation target)
    citingLocates : Locates (spanOf (statementPull use)) (statement use)
    citedStatement : PNF.PredicateNormalAssertion
    locates : Locates (spanOf target) citedStatement
open TargetReentry public

-- Existing reviewed part/axis evidence is required; exact target span must
-- be the one reviewed. Parsing/retrieving the target cannot build this.
record ReviewedReentry {scope : W.StudyWorldScope} {use : CitationUse scope}
    {Resolves : CitationUse scope → E.EvidenceManifestation → Set}
    {Locates : E.EvidenceSpan → PNF.PredicateNormalAssertion → Set}
    (entry : TargetReentry use Resolves Locates)
    (axis : W.Axis scope) : Set₁ where
  constructor reviewedReentry
  field
    review : W.ReviewedPartAxisEvidence scope (referencedStudy use) (targetPart entry) axis
    exactReviewedSpan : E.observationSpan (W.canonicalObservation review) ≡ spanOf (target entry)
    exactReviewedManifestation :
      SLR.FullTextArtifactReceipt.canonicalManifestation
        (SLR.SLRSourceReviewPacket.fullText (W.packet review)) ≡ manifestation (target entry)
    exactReviewedRevision :
      SLR.FullTextArtifactReceipt.canonicalSourceRevision
        (SLR.SLRSourceReviewPacket.fullText (W.packet review)) ≡ revision (target entry)
open ReviewedReentry public

-- A review at the exact passage is still not an inferential bridge from
-- cited proposition to citing obligation. The application must supply it,
-- with its design, scope, treatment and reviewer provenance.
record ReviewedCitationUse {scope : W.StudyWorldScope} {use : CitationUse scope}
    {Resolves : CitationUse scope → E.EvidenceManifestation → Set}
    {Locates : E.EvidenceSpan → PNF.PredicateNormalAssertion → Set}
    (entry : TargetReentry use Resolves Locates) (axis : W.Axis scope)
    (Warrants : ReviewedReentry entry axis → Set) : Set₁ where
  constructor reviewedCitationUse
  field
    locatedReview : ReviewedReentry entry axis
    warrant : Warrants locatedReview

-- A source-specific design finding must name the *same* obligation.
-- A partial finding is retained, not silently promoted to full closure.
-- FullScopeFinding is a classification only; it does not supply review,
-- evidence admission, or the application-specific ReviewedCitationUse warrant.
record CitationFinding {scope : W.StudyWorldScope} (use : CitationUse scope) : Set where
  constructor citationFinding
  field
    finding : Design.EvidenceForObligation
    obligationIsExact : Design.obligation finding ≡ obligation use
open CitationFinding public

data FullScopeFinding {scope : W.StudyWorldScope} {use : CitationUse scope}
    (review : CitationFinding use) : Set where
  fullScopeCoded : Design.finding (finding review) ≡ Design.fullyAdmissible →
    FullScopeFinding review

partialCannotBeFullScope : ∀ {scope} {use : CitationUse scope}
  (review : CitationFinding use) →
  Design.finding (finding review) ≡ Design.partiallyAdmissible →
  FullScopeFinding review → ⊥
partialCannotBeFullScope review partial (fullScopeCoded full) =
  different (trans (sym partial) full)
  where
  different : Design.partiallyAdmissible ≡ Design.fullyAdmissible → ⊥
  different ()

-- Same exact request can share materialization, but two occurrences must
-- retain their distinct use/obligation/review records. This lemma is
-- equality of the formal materializer, not a measured cache/runtime claim.
sharedSpan : ∀ {scope s p q}
  (left : PartPull scope s p) (right : PartPull scope s q) →
  request left ≡ request right → spanOf left ≡ spanOf right
sharedSpan left right equal =
  cong (λ req → Reducer.materializedSpan (Reducer.sharedReducerMaterializeLazySpan req)) equal

-- Two uses of one target (e.g. a result vs a method) cannot be replaced
-- by target identity alone. Synthetic regression, not actual AERO rows.
data Use : Set where resultUse methodUse : Use

targetOnly : Use → ⊤
targetOnly _ = tt

useIdentity : Use → Use
useIdentity u = u

targetOnlyDefect : D.ConsumerNonDescentWitness targetOnly useIdentity
targetOnlyDefect = D.consumerNonDescentWitness resultUse methodUse refl (λ ())

targetOnlyInsufficient : D.ConsumerSufficient targetOnly useIdentity → ⊥
targetOnlyInsufficient = D.nonDescentWitnessBlocksSufficiency targetOnlyDefect

-- Method revision can reopen a result-based review and its consumer even
-- when the citing sentence has unchanged bytes. Reuse existing reverse
-- dependency closure; actual edges must be supplied from reviewed uses.
methodToConsumer : ∀ {Artifact : Set} {Depends : Artifact → Artifact → Set}
  {method result reviewedUse consumer : Artifact} →
  Depends method result → Depends result reviewedUse → Depends reviewedUse consumer →
  Dep.ReopeningObligation Depends method consumer
methodToConsumer a b c =
  Dep.obligationsCompose (Dep.oneEdgeCreatesReopeningObligation a)
    (Dep.obligationsCompose (Dep.oneEdgeCreatesReopeningObligation b)
      (Dep.oneEdgeCreatesReopeningObligation c))
