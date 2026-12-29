# Alice Brown corpus loom expansion roadmap — full-profile intake

**Date:** 29 December 2026  
**Repository:** `chboishabba/dashi_agda`  
**Status:** roadmap and intake-control document; no new Agda source records or formal lemmas are added by this document.  
**Prepared by:** Johl Brown / DASHI for the corpus-loom audit and formalisation plan. This attribution covers the synthesis, audit and proposed formal work, not authorship of any listed source.

## 1. Corrected count

The current canonical loom contains **nine source-bound paper/item records**. This is verified in `DASHI/Biology/EducationCorpusSourceRegistry.agda`, in the definition of `canonicalEducationCorpusPapers`:

1. Dann et al. — AI-assisted student-feedback classification (2024).
2. Pabel, Brown & Pryce — humour framework fibre, historically anchored to the HERDSA item and now linked to its published manifestation (2025/2026).
3. Brown & Kimber — student voice and epistemic agency (2026).
4. Getenet, Burke, Fanshawe & Brown — student-identified online-learning support strategies (2026).
5. Finn & Brown — ecology of data and custodianship (2025).
6. Leslie, Brown & Larsen — parental allyship conceptual lens (2025).
7. Leslie et al. — advocacy/allyship distinction (2024).
8. Leslie, Fanshawe, Larsen & Brown — parent–school partnership barriers (2025).
9. O'Connor & Brown — parental fear and children's independent mobility (2013).

The current count is therefore:

[
|\texttt{canonicalEducationCorpusPapers}| = 9.
]

The publication/version index is a separate view. It may contain multiple manifestations of one fibre and must not be counted as nine-plus independent papers. The existing registry explicitly distinguishes canonical fibres, publication versions and discovery-only entries.

## 2. What the supplied full set is

The attached text is a Google Scholar-style profile export, not a deduplicated corpus. It contains a mixture of:

- canonical corpus items already represented in the nine-row registry;
- additional Alice-authored or co-authored education, online-learning, early-childhood, family-research and SoTL works;
- different manifestations of the same work: article, conference paper, accepted manuscript, book chapter, book, repository copy and news item;
- unpublished manuscripts, abstracts, presentations and practical resources;
- unrelated or homonymous records, including medical, physics, radioactivity and historical-library items;
- records with incomplete metadata, malformed titles or absent year/venue fields.

Accordingly, the full set is an **intake inventory**, not a new canonical count. The exact deduplicated total must be paid by the Phase 0 audit below. No number of Scholar display rows is to be promoted as the number of papers.

## 3. Intake classification rules

Every supplied record must receive exactly one provisional intake status before it can enter the canonical registry:

- `canonical-current`: already represented by one of the nine current source fibres;
- `candidate-new-fibre`: plausibly a distinct Alice-authored/co-authored scholarly work relevant to the education corpus;
- `manifestation-of-existing-fibre`: article, chapter, conference, accepted manuscript or repository version of an existing work;
- `contextual-adjacent`: potentially useful for the Alice research trajectory but not part of the core loom;
- `discovery-only`: useful as a lead but not yet source-admitted;
- `exclude-unrelated`: unrelated, homonymous, medical/physics/historical, or otherwise outside the declared corpus scope;
- `exclude-non-source`: news, publicity, abstract, presentation listing or unpublished item unless a later project-specific decision admits it as a clearly labelled source role;
- `needs-author-review`: ambiguous identity, title, version lineage, authorship or scope.

No record is admitted solely because it appears in the supplied export.

## 4. Attribution firewall

The following rules remain mandatory:

1. A source paper retains its own authors, methods, population, setting, result and limitation.
2. A cross-paper relationship is labelled `crossPaperInference` and credited to the DASHI synthesis, not retroactively to the source authors.
3. A formal Agda object represents a typed relation or boundary; it is not evidence that a pedagogical effect occurred.
4. A candidate ESD relationship remains candidate-only until source spans, review decisions and context-transfer obligations are paid.
5. A bibliographic manifestation does not create a new independent paper unless a source audit establishes distinct work identity.
6. Parent, child, student, teacher, researcher and institutional observer fibres remain distinct.
7. Missing source evidence remains missing; it is never filled by a nearby paper, a repository label or a formal type.
8. The existing nine-fibre loom is extended only through an explicit, reversible admission decision.

## 5. Phased work plan and deliverables

### Phase 0 — inventory normalisation and count gate

**Purpose:** convert the supplied profile dump into a traceable intake ledger.

**Deliverables**

- A row-level intake ledger with stable row ID, supplied title, authors, venue, year, citation display, source URL/DOI where available, and raw-text locator.
- Normalised title and author strings.
- A work-family key for article/chapter/conference/accepted-manuscript/repository versions.
- Provisional status from the seven-way classification above.
- Explicit duplicate and homonym decisions.
- An exact count of:
  - supplied display rows;
  - distinct work families;
  - candidate new fibres;
  - manifestations;
  - contextual-adjacent items;
  - exclusions;
  - unresolved rows.
- A signed count receipt stating that no Scholar-display count is treated as a corpus count.

**Exit condition:** every supplied row has one status, one provenance locator and either a work-family key or an unresolved reason.

### Phase 1 — source admission and metadata verification

**Purpose:** admit only source-bound items with recoverable metadata.

**Deliverables**

- A proposed extension to `EducationCorpusSourceRegistry.agda` as a separate review branch, not directly on the canonical list.
- For each candidate source: title, complete author list, DOI or explicit no-DOI reason, venue, year, volume/issue/pages, contribution, boundary and metadata-verification receipt.
- A source-role field distinguishing article, chapter, book, conference, practitioner resource, thesis, unpublished manuscript, news or other.
- A version-lineage table connecting accepted manuscripts, conference items, published articles and book chapters.
- An author/coauthor review queue for ambiguous identity and version decisions.

**Exit condition:** candidate rows are source-admitted or explicitly rejected; no ambiguous row is silently promoted.

### Phase 2 — corpus-loom relation audit

**Purpose:** determine which admitted fibres belong in the canonical loom and which remain adjacent.

**Deliverables**

- A relation matrix against the existing eight cross-paper relation records.
- A source-to-relation rationale for every new edge.
- A rejected-edge ledger recording tempting but unsupported links.
- A revised developmental braid only where the new fibre changes the interpretation.
- A preservation receipt showing that the original nine fibres and their source boundaries remain unchanged.

**Exit condition:** every new relation has a source-side rationale, claim register and non-promotion boundary.

### Phase 3 — ESD/SoTL prior-art and independent-challenge pass

**Purpose:** test whether new corpus material genuinely contributes to the Digital-ESD and SoTL lanes.

**Deliverables**

- A prior-art crosswalk to:
  - `CrossPaperDialecticalDevelopment`;
  - `AliceBrownDigitalESDEpistemicGovernanceBridgeExact`;
  - `DigitalESDTransferablePedagogicalPrinciplesExact`;
  - `DigitalESDReciprocalBraidExact`;
  - `DigitalESDParticipantGovernanceContextTransferExact`;
  - `DigitalESDOpenKnowledgeCommonsCollaborationExact`;
  - existing student-voice, support-strategy, ecology-of-data, allyship and interpretive-coding owners.
- An EfS-first coding pass performed without showing coders the seven digital-principle labels.
- A record of convergence, tension, unmatched obligations, alternative readings and rejected groupings.
- A decision for each candidate: support, narrow, split, merge, retain as adjacent, or defeat.
- A strict statement of whether the new item changes a source claim, a cross-paper interpretation, a formal boundary or only the bibliography.

**Exit condition:** no “new principle” is proposed merely because a new citation was found.

### Phase 4 — formalisation preparation

**Purpose:** formalise only after the source and relation decisions are paid.

**Deliverables**

- A reviewed source manifest and exact-head revision receipt.
- A minimal new module plan, with reuse of existing owners wherever possible.
- Focused regressions for count, identity, provenance, version lineage and non-promotion.
- A local Agda check of the new module and all changed imports.
- A manuscript-facing change log separating source evidence, interpretation, formal representation and hypothesis.

**Exit condition:** formalisation is reproducible from the admitted manifest and does not create a second ontology.

## 6. Exact remaining lemma targets

These are proposed names and statement targets, not yet claims that the lemmas exist or have been kernel-checked.

### A. Count and admission

- `canonicalCorpusCountExact`: the admitted canonical list has the recorded count.
- `canonicalCorpusKeysNoDuplicate`: canonical source keys are pairwise distinct.
- `admissionStatusDoesNotConferAuthority`: admission metadata cannot promote a source claim beyond its declared register.
- `intakeRowHasExactlyOneStatus`: every intake row receives exactly one classification status.
- `unresolvedIntakeRowCannotEnterCanonicalList`: unresolved rows cannot inhabit the canonical source list.

### B. Work identity and manifestations

- `sameFibreManifestationsShareStableFibreKey`: publication versions preserve a stable work/fibre identity.
- `distinctFibreKeysHaveDistinctCanonicalIdentity`: distinct admitted keys cannot be collapsed by title similarity alone.
- `manifestationDoesNotIncreaseFibreCount`: adding a version or repository copy leaves the canonical fibre count unchanged.
- `conferenceToPublicationLineageRequiresReceipt`: a conference item and later publication are linked only by an explicit lineage receipt.
- `acceptedManuscriptDoesNotCreateIndependentFinding`: an accepted manuscript does not create a second empirical result without a distinct study/source decision.

### C. Attribution and relation safety

- `sourceClaimRegisterPreservedUnderLoomExtension`: adding a fibre preserves each source claim's original register.
- `crossPaperInferenceIsNotSourcePaperClaim`: a loom edge cannot be read as a claim made by either endpoint author.
- `formalExtensionDoesNotPromoteEmpiricalEffect`: an Agda inhabitant does not establish a measured educational or ESD effect.
- `observerFibresRemainDistinctUnderJoin`: student, parent, teacher, researcher and institutional projections are not silently identified.
- `candidatePrincipleRequiresIndependentChallenge`: a candidate principle cannot be promoted without an independent challenge/review receipt.

### D. Revision and compatibility

- `loomExtensionPreservesOldProjection`: an admitted extension restricts to the existing nine-fibre loom.
- `oldRelationWitnessesRemainValidAfterExtension`: previously paid relation witnesses remain valid after adding new fibres.
- `newFibreDoesNotRewriteHistoricalAttribution`: later publication/version reconciliation cannot rewrite the historical source owner.
- `contextTransferRequiresAdmission`: a source-to-ESD context transfer remains non-automatic.
- `selectiveReopenOnSourceRevision`: a changed source revision reopens only dependent relation/evidence cells.

## 7. Outstanding welds against prior art

The following welds are required before formalisation is considered complete:

1. **Registry weld:** intake manifest → `EducationCorpusSourceRegistry`, with exact source keys and metadata receipts.
2. **Loom weld:** registry extension → `AliceBrownCorpusLoom`, preserving the nine-fibre canonical object and all non-flattening fields.
3. **Dialectical weld:** each new cross-paper edge → `CrossPaperDialecticalDevelopment`, with explicit claim register and relation kind.
4. **Version weld:** historical conference/draft/article/book manifestations → existing publication-version index, without multiplying fibres.
5. **Governance weld:** new sources → `AliceBrownDigitalESDEpistemicGovernanceBridgeExact`, retaining the existing anti-collapse boundaries.
6. **Principle weld:** only admitted, source-bounded relations → `DigitalESDTransferablePedagogicalPrinciplesExact`; no direct citation-to-principle promotion.
7. **Reciprocity weld:** ESD-side challenge → `DigitalESDReciprocalBraidExact`, preserving rupture, non-transfer and context-transfer receipts.
8. **Evidence weld:** exact source spans and review packets → SourceAudit/PNF/open-axis owners; metadata alone cannot pay evidence admission.
9. **Regression weld:** count, identity, attribution, versioning and non-promotion regressions run at the exact target head.
10. **Manuscript weld:** coauthor-approved source set, attribution wording, paper type, GenAI disclosure and permissions are recorded separately from the code.

## 8. Immediate next actions

1. Build the Phase 0 intake ledger from the supplied text.
2. Produce the exact deduplicated count and a reconciliation table against the current nine rows.
3. Ask for author/coauthor decisions only on rows marked `needs-author-review`.
4. Admit a small, high-confidence first tranche before attempting broad formalisation.
5. Run the prior-art crosswalk and independent EfS challenge on that tranche.
6. Formalise the count, lineage and non-promotion lemmas first; defer new conceptual principles until the evidence audit is complete.

**Non-promotion statement:** this roadmap adds no new source claim, no new empirical result and no validated ESD effect. It records the work required to determine whether the supplied full set should extend the canonical loom.
