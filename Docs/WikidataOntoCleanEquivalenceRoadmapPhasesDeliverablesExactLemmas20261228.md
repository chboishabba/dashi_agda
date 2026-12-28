# DASHI / OntoClean / Wikidata equivalence roadmap

**Date:** 2026-12-28  
**Status:** implementation roadmap  
**Target repository:** [chboishabba/dashi_agda](https://github.com/chboishabba/dashi_agda)  
**Target branch:** `agent/wikidata-ontoclean-equivalence-roadmap-20261228`

## 0. Purpose and correction gate

This roadmap defines the work needed to produce a technically defensible comparison between OntoClean and the DASHI Wikidata repair architecture, followed by a bounded Wikidata domain pilot.

The prior explanatory PDF contained an OntoClean notation defect. It listed only partial sign choices for the four metaproperties. The corrected work must use the complete notation before making any crosswalk claim.

Guarino and Welty's primary overview states that each metaproperty letter is preceded by `+`, `-`, or `~`.

| Metaproperty | Positive | Negative | Anti |
| --- | --- | --- | --- |
| Rigidity | `+R` rigid | `-R` not rigid | `~R` anti-rigid |
| Identity | `+I` carries an identity criterion | `-I` does not carry an identity criterion | `~I` anti-identity |
| Unity | `+U` carries a common unity criterion | `-U` does not carry a common unity criterion | `~U` anti-unity |
| Dependence | `+D` dependent | `-D` independent | `~D` anti-dependent |

The document must cite the [official OntoClean overview](https://www.loa-cnr.it/Papers/GuarinoWeltyOntoCleanv3.pdf), especially the notation discussion and the worked metaproperty assignments. It must distinguish `-R` from `~R`, and `-I` from `~I`. A class annotation is incomplete when it omits a determination that is required by the chosen OntoClean analysis.

## 1. Scope

The work has two connected but independent outputs.

### OntoClean equivalence layer

This layer establishes what can be said about the relationship between OntoClean and DASHI.

It must:

- reproduce OntoClean's notation correctly;
- state the intended semantics of all relevant determinations;
- map each determination to an explicit DASHI carrier or mark the mapping as open;
- state the admissible-subsumption rules being reused;
- distinguish source-owned OntoClean results from DASHI-local extensions;
- provide Agda declarations and negative witnesses for the claimed correspondence.

### Wikidata repair pilot

This layer tests the proposal on a bounded, revision-pinned Wikidata domain.

It must:

- inventory the current graph;
- classify statements by constitution, agency/history and role/frame;
- retain provenance and disagreement;
- generate candidate changes;
- compare current and sandbox query results;
- expose the proposed guardrails;
- obtain human review before any community-facing edit proposal.

The pilot is evidence for the proposal. It is not a claim that the whole Wikidata ontology has already been refactored.

## 2. Architectural position

The proposed DASHI extension is inspired by OntoClean and is not a restatement of OntoClean.

OntoClean supplies metaproperties and constraints on taxonomic subsumption. DASHI adds:

- source and transcription correspondence;
- cross-ontology alignment;
- target-graph diagnostics;
- query-indexed interpretation;
- dependent evidence and authority;
- source reopening;
- bounded repair proposals;
- consumer-specific projection adequacy;
- explicit unresolved and contested states.

The intended semantic carrier is a dependent construction of the form

```text
Constitution
  -> Agency/history indexed by constitution
  -> Frame
  -> Role indexed by constitution, history and frame
```

Constitution, agency/history and role are independent coordinates when the evidence supports that distinction. They are not mandatory blank fields for every Wikidata item.

P279 remains a generalisation relation. The repair question is whether a proposed P279 edge is admissible for the declared predicate meanings and intended consumers. A role or use may itself have a valid generalisation hierarchy. That does not make the role a valid superclass of every physical constitution that can instantiate it.

## 3. Existing owners to reuse

The implementation must reuse existing owners.

| Existing owner | Reuse obligation |
| --- | --- |
| [WikidataRepairProposal.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Cognition/PNF/WikidataRepairProposal.agda) | Use the existing review-only repair targets, operations, evidence and authority boundary. |
| [OntologyRepairCompletionExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Ontology/OntologyRepairCompletionExact.agda) | Reuse evidence-dependent routing to underspecification, hold-for-review and bad-superclass removal. |
| [WikidataWorkingGroupEverything.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Ontology/WikidataWorkingGroupEverything.agda) | Attach the new equivalence surface to the focused Wikidata import graph. |
| [WikidataWorkingGroupHandoff.md](https://github.com/chboishabba/dashi_agda/blob/master/Docs/WikidataWorkingGroupHandoff.md) | Preserve the source, transcription, alignment and target graph attribution fibre. |
| [WikidataDeliberationGovernanceExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Ontology/WikidataDeliberationGovernanceExact.agda) | Reuse closure admission and community authority obligations. |
| [WikidataWarfareFibreExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Ontology/WikidataWarfareFibreExact.agda) | Reuse the distinction between class type, P279 inheritance and P279-star query reachability. |
| [WikidataEpistemicBridge.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Ontology/WikidataEpistemicBridge.agda) | Reuse evidence, source, snapshot, interpretation and contestability coordinates. |
| [WikidataRepairReopeningExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Ontology/WikidataRepairReopeningExact.agda) | Reuse exact reopening from the repair surface to the original source state. |
| [SLRWikidataTypedTraversalParetoExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Interop/SLRWikidataTypedTraversalParetoExact.agda) | Reuse typed P31/P279 routes and the boundary between route ranking and truth ranking. |
| [SLRGWBSupervisedTypeClosureExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Interop/SLRGWBSupervisedTypeClosureExact.agda) | Reuse revision pinning, per-node digests and bounded closure. |
| [GovernedResidualOntologyLearning.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Interop/GovernedResidualOntologyLearning.agda) | Keep latent type, split and disjointness outputs as proposals. |
| [ExternalContextSafetyBoundary.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Interop/ExternalContextSafetyBoundary.agda) | Keep external retrieval and closure as bounded receipt-backed inputs. |

No duplicate repair carrier, ontology authority carrier, Wikidata statement carrier or SLR route planner should be introduced.

## 4. Phases and deliverables

### P0 - Source and notation lock

**Goal:** establish the authoritative OntoClean source and prevent another notation error.

**Deliverables**

- `Docs/support/OntoCleanSourceAndNotation.md`
- complete `+/-/~` table for R, I, U and D;
- page and section locators for the notation;
- distinction between negative and anti metaproperties;
- bibliography for the overview and original OntoClean papers;
- attribution boundary between Guarino and Welty and DASHI.

**Exact acceptance lemmas**

These are documentation-level contracts and should be mirrored in Agda constants where useful.

- `ontocleanSignsAreThreeWay`
- `ontocleanRigidityDeterminationsAreDistinct`
- `ontocleanIdentityDeterminationsAreDistinct`
- `ontocleanUnityDeterminationsAreDistinct`
- `ontocleanDependenceDeterminationsAreDistinct`
- `missingOntoCleanDeterminationBlocksEquivalence`

**Gate**

No later phase may describe a crosswalk as OntoClean-compatible until P0 records all determinations used by the pilot.

### P1 - DASHI metaproperty carrier

**Goal:** represent OntoClean annotations without confusing them with DASHI truth, authority or Wikidata statements.

**Deliverable**

`DASHI/Ontology/OntoCleanMetapropertyExact.agda`

**Required declarations**

- `MetapropertySign`
- `RigidityDetermination`
- `IdentityDetermination`
- `UnityDetermination`
- `DependenceDetermination`
- `OntoCleanAnnotation`
- `OntoCleanAnnotationEvidence`
- `OntoCleanSourceReceipt`
- `OntoCleanAnnotationStatus`

**Exact lemmas**

- `allRigiditySignsRepresented`
- `allIdentitySignsRepresented`
- `allUnitySignsRepresented`
- `allDependenceSignsRepresented`
- `annotationCarriesSourceReceipt`
- `annotationDoesNotCreateOntologyAuthority`
- `annotationDoesNotCreateWikidataClaimTruth`
- `annotationEqualityRequiresSameSourceAndFrame`
- `missingAnnotationIsNotNegativeAnnotation`
- `antiRigidityIsDistinctFromNonRigidity`
- `antiIdentityIsDistinctFromNoIdentityCriterion`

The last two lemmas are mandatory because they directly address the defect identified in review.

### P2 - OntoClean subsumption constraints

**Goal:** formalise the admissibility rules used by the comparison.

**Deliverable**

`DASHI/Ontology/OntoCleanSubsumptionConstraintExact.agda`

**Required declarations**

- `SubsumptionEdge`
- `PredicateMeaning`
- `SubsumptionConstraint`
- `AdmissibleSubsumption`
- `ForbiddenSubsumption`
- `ConstraintCounterexample`

**Exact lemmas**

- `antiRigidRoleCannotSubumeRigidConstitution`
- `dependentRoleCannotSubumeRigidIndependentType`
- `identityMismatchBlocksBackbonePromotion`
- `unityMismatchBlocksBackbonePromotion`
- `subsumptionConstraintIsMeaningIndexed`
- `subsumptionConstraintDoesNotDeleteSourceStatement`
- `forbiddenEdgeProducesRepairCandidate`
- `repairCandidateRequiresEvidenceBeyondAnnotation`

The spelling of `subsumption` and all public names must be checked before commit.

The role rule must be stated over annotated predicate meanings. It must not be presented as a theorem that every P279 edge with a role-like label is invalid.

### P3 - OntoClean backbone extraction

**Goal:** define the rigid backbone as an analysis result and connect it to existing DASHI fibres.

**Deliverable**

`DASHI/Ontology/OntoCleanBackboneFibreExact.agda`

**Required declarations**

- `BackbonePredicate`
- `BackboneInclusion`
- `BackboneExtraction`
- `NonBackboneProjection`
- `BackboneResidual`

**Exact lemmas**

- `rigidPredicatesProjectToBackbone`
- `backboneMembershipPreservesIdentityWitness`
- `backboneMembershipPreservesUnityWitness`
- `nonRigidPredicateRetainsProjectionResidual`
- `roleProjectionDoesNotImplyBackboneMembership`
- `backboneExtractionIsConsumerIndexed`
- `backboneExtractionDoesNotEstablishGlobalCompleteness`

This phase should reuse the existing fibre and projection owners. It must not invent a second generic fibre type.

### P4 - Constitution, agency/history and role/frame bridge

**Goal:** formalise the proposed extension beyond OntoClean.

**Deliverable**

`DASHI/Ontology/WikidataConstitutionAgencyRoleBridgeExact.agda`

**Required declarations**

- `ConstitutionCoordinate`
- `AgencyHistoryCoordinate`
- `RoleFrameCoordinate`
- `ConstitutionAgencyRoleClaim`
- `ProjectionFrame`
- `DifferenceJoin`
- `ContentionState`
- `ProjectionEvidence`

**Exact lemmas**

- `sharedConstitutionMayHaveMultipleRoleFrames`
- `roleFrameDoesNotRewriteConstitution`
- `agencyHistoryDoesNotBecomeConstitutionByProjection`
- `differenceJoinRetainsBothClaims`
- `contentionIsDistinctFromMissingEvidence`
- `contentionIsDistinctFromContradiction`
- `projectionRequiresFrame`
- `projectionRequiresProvenance`
- `unresolvedProjectionDoesNotPromote`
- `sameBaseDifferentFrameNeedNotBeSameClaim`
- `sameRoleDifferentBaseNeedNotBeSameConstitution`

This is the main DASHI extension. It must be labelled as DASHI-local and must not be attributed to OntoClean.

### P5 - Query-indexed factorisation and counterexamples

**Goal:** prove when a projection is sufficient for a consumer and construct exact witnesses when it is not.

**Deliverable**

`DASHI/Ontology/WikidataOntoCleanConsumerFactorisationExact.agda`

**Required declarations**

- `Consumer`
- `Projection`
- `FactorsThrough`
- `ConsumerSufficiency`
- `ProjectionFailure`
- `ResidualCarrier`

**Exact lemmas**

- `consumerSufficiencyFactorsThroughProjection`
- `projectionFailureHasSameProjectionDifferentConsumerWitness`
- `roleConsumerMayRequireFrameResidual`
- `constitutionConsumerMayIgnoreRoleResidual`
- `sourceConsumerRequiresProvenanceResidual`
- `queryIndexIsPartOfInterpretation`
- `sameSurfaceDifferentConsumerDoesNotImplySameAnswer`
- `boundedQueryPreservationRequiresCoverageReceipt`
- `observedQueryPreservationDoesNotImplyGlobalPreservation`

This phase connects the OntoClean comparison to existing `FactorsThrough`, `WrongType`, `SufficientConsumer` and projection-adequacy work.

### P6 - Repair proposal and governance bridge

**Goal:** turn an inadmissible or underspecified edge into a reviewable proposal.

**Deliverable**

`DASHI/Ontology/WikidataOntoCleanRepairBridgeExact.agda`

**Required declarations**

- `OntoCleanFinding`
- `RepairProposalFromFinding`
- `RepairReviewState`
- `RepairAuthority`
- `RepairAdmission`

**Exact lemmas**

- `forbiddenSubsumptionRoutesToRepairProposal`
- `weakEvidenceRoutesToHoldForReview`
- `structuralEvidenceCannotAssertOntologyTruth`
- `repairProposalRetainsOriginalEdge`
- `repairProposalRetainsSourceEvidence`
- `communityAuthorityRequiredForTargetRevision`
- `creatorAuthorityRequiredForSourceRevision`
- `proposalHistoryDoesNotPayConsensus`
- `closureAdmissionRequiresIndependentWitnesses`
- `repairReopensToSourceState`

P6 must reuse `WikidataRepairProposal`, `OntologyRepairCompletionExact`, `WikidataRepairReopeningExact` and `WikidataDeliberationGovernanceExact`.

### P7 - Bounded Wikidata domain pilot

**Goal:** demonstrate the proposal on a domain that a human editor can inspect.

**Recommended first domain**

Worship structures and related places are a useful first specimen because Q1370598 visibly mixes built structure, religious site, facility, religion and use. The pilot must also include negative controls that should remain valid.

**Deliverables**

- revision-pinned item and statement inventory;
- explicit QID-based candidate detector;
- current graph export;
- Constitution / Agency-History / Role-Frame annotation table;
- source and qualifier inventory;
- proposed sandbox graph;
- before-and-after query suite;
- human review table;
- unresolved and rejected candidate table;
- size and consistency measurements.

**Exact pilot predicates**

- `P31` instance of
- `P279` subclass of
- `P366` has use
- `P361` part of
- `P527` has part
- `P131` located in the administrative territorial entity
- `P1269` facet of
- source, qualifier, rank and statement identity fields

**Exact pilot lemmas**

- `pilotSnapshotRevisionPinned`
- `pilotEveryStatementHasIdentity`
- `pilotP279CandidatesAreExplicitlyTyped`
- `pilotRoleCandidateRetainsP366Evidence`
- `pilotConstitutionCandidateRetainsP31P279Evidence`
- `pilotCandidateDoesNotBecomeEdit`
- `pilotOriginalGraphReopens`
- `pilotQueryComparisonHasCoverageReceipt`
- `pilotChangedAnswerHasExplanation`
- `pilotRejectedCandidateRemainsRecorded`
- `pilotHumanReviewIsPerRow`
- `pilotSizeMeasurementIsReproducible`

### P8 - Guardrails and sandbox validation

**Goal:** show that the proposal can be enforced or audited without silently blocking legitimate modelling.

**Deliverables**

- EntitySchema or equivalent shape specification for the pilot;
- SPARQL audit queries;
- negative controls;
- regression fixtures;
- sandbox edit generator;
- guardrail report;
- rollback and reopening receipt.

**Exact guardrail obligations**

- `guardrailFlagsRoleAboveRigidConstitution`
- `guardrailDoesNotFlagRoleHierarchyByLabelAlone`
- `guardrailRequiresTypedPredicateEvidence`
- `guardrailPreservesDisputedStatements`
- `guardrailSeparatesWarningFromEditPermission`
- `guardrailReportsFalsePositiveControls`
- `guardrailReportsFalseNegativeBoundary`
- `guardrailIsRevisionScoped`
- `guardrailIsDomainScopedUntilGeneralised`

### P9 - Human-vetted handoff

**Goal:** produce the artifact Peter requested.

**Deliverables**

- short working-group summary;
- full technical document;
- machine-readable candidate table;
- sandbox export;
- query comparison report;
- guardrail report;
- list of accepted, rejected, disputed and unresolved rows;
- explicit request for domain-editor review.

**Acceptance condition**

The handoff must allow a reviewer to inspect one candidate from source through proposed repair, query consequence, human decision and reopening receipt.

## 5. Pilot data model

Each candidate row should contain at least:

| Field | Requirement |
| --- | --- |
| Item QID | Revision-pinned target item |
| Statement identity | Native statement identifier or explicit reconstruction identifier |
| Property | P31, P279, P366 or another selected predicate |
| Value | Target QID or typed no-value/some-value state |
| Current rank | Retained as metadata |
| Qualifiers | Retained without semantic promotion |
| References | Retained as source evidence |
| Constitution reading | Current interpretation and confidence |
| Agency/history reading | Current interpretation and confidence |
| Role/frame reading | Current interpretation and confidence |
| OntoClean tags | Complete `+/-/~` annotations where applicable |
| DASHI finding | Admissible, underspecified, suspicious or conflicting |
| Repair operation | Split, underspecify, remove bad superclass, remove redundant superclass, latent type or hold |
| Provenance | Source, snapshot, interpreter and checker |
| Review state | Proposed, accepted, rejected, disputed or unresolved |
| Query impact | Before, after, explanation and coverage receipt |

## 6. Required negative controls

The pilot must include cases that prevent the detector from reducing OntoClean to string matching.

At minimum:

- a valid rigid physical superclass;
- a valid hierarchy of roles;
- a role that is anti-rigid but correctly placed under a role superclass;
- a de facto use claim that does not imply physical constitution;
- a physical class with a legitimate P366 use;
- a disputed claim whose evidence is insufficient for deletion;
- a lexical false positive containing words such as structure, site or place;
- a class with `-I` that must not be labelled `~I`;
- a class with `-R` that must not be labelled `~R`.

## 7. Non-goals and claim boundaries

This work must not claim:

- that OntoClean and DASHI are formally equivalent before P0-P5 are complete;
- that every mixed P279 graph is erroneous;
- that OntoClean supplies the Constitution / Agency / Role model;
- that a finite Wikidata slice is the complete global graph;
- that a route rank is a truth rank;
- that a diagnostic is an ontology edit;
- that a candidate proposal has community authority;
- that delta encoding reduces Wikidata until the pilot measures it;
- that the pilot authorises edits to live Wikidata.

## 8. Completion definition

The roadmap is complete when:

1. P0's notation is source-checked and all `+/-/~` determinations are represented.
2. P1-P3 compile and the correspondence carrier is attached to the Wikidata import graph.
3. P4-P6 compile and preserve the DASHI authority and reopening boundaries.
4. P7 produces a revision-pinned pilot inventory.
5. P8 produces a functioning sandbox and guardrail report.
6. P9 produces a human-vetted handoff.
7. The final document states which claims are proved, conditional, measured, disputed or open.

The output should be presented as a verified crosswalk plus pilot evidence. The formal bridge and the Wikidata community's modelling authority remain separate responsibilities.

## 9. Attribution

OntoClean terminology, notation and source claims belong to Nicola Guarino and Christopher A. Welty. The primary reference is:

Guarino, Nicola, and Christopher A. Welty. “An Overview of OntoClean.” In *Handbook on Ontologies*, Springer, 2004. [Official PDF](https://www.loa-cnr.it/Papers/GuarinoWeltyOntoCleanv3.pdf).

Wikidata's data model and live statements remain attributable to Wikidata and its contributors. DASHI and SLR modules are identified by their repository owners and linked paths. The Constitution / Agency-History / Role-Frame crosswalk, exact lemma schedule and pilot specification are a new DASHI planning synthesis.

