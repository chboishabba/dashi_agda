# Alice Brown corpus — Phases 0–2 implementation ledger

**Branch:** `codex/alice-brown-phase0-2-20261229`  
**Base:** `master` at `f4f89f421c4a589f79c5acf4e9d1adcd2971a390`  
**Status:** Phases 0–2 implemented as a provenance-controlled intake and audit layer. Agda formalisation of newly admitted rows is deliberately deferred to the next tranche.

## Phase completion statement

This branch closes the operational work for:

- **Phase 0:** inventory, identity and count gate;
- **Phase 1:** source-admission schema and staged admission decisions;
- **Phase 2:** corpus-loom relation audit and prior-art mapping.

It does **not** claim that every candidate work has passed DOI/full-text verification, that every source is a canonical loom fibre, or that any new empirical effect has been established.

## Phase 0 — inventory and count gate

### Intake totals

| Intake layer | Rows | Meaning |
|---|---:|---|
| Existing canonical fibres | 9 | Already admitted in `EducationCorpusSourceRegistry` |
| Profile-derived provisional rows | 70 | Working rows from the supplied profile export |
| CV-derived additions | 16 | Previously unrepresented CV source/output records |
| **Total provisional intake rows** | **86** | Rows requiring identity/status resolution |
| Known duplicate/identity collision | 1 | Critical-narrative row requires work-family resolution |
| **Working distinct-family estimate** | **85** | Provisional only; final count requires metadata receipts |

The 85 figure is a working identity estimate, not a claim that 85 items belong in the final loom. The intake includes journal articles, books, chapters, reports, tools, DVDs, public/professional outputs and under-review manuscripts.

### Stable row identifiers

- `AB-P001`–`AB-P070`: profile-export intake rows.
- `AB-C001`–`AB-C016`: CV-only additions.
- `AB-M001` onward: manifestation/version rows.
- `AB-X001` onward: excluded or homonymous rows.

The full working titles and grouping are recorded in `AliceBrownCanonicalSourceInventory20261229.md`. This ledger adds the row/status model and count receipt without copying the raw profile dump into Agda.

### Required identity fields

Every row must carry:

- stable row ID;
- supplied title and author string;
- normalised title and author list;
- work-family key;
- source type;
- year and venue;
- DOI/URL or explicit no-DOI reason;
- source provenance locator;
- version/manifestation relation;
- intake status;
- attribution owner;
- claim register;
- verification state;
- exclusion or uncertainty reason where applicable.

### Phase 0 acceptance checks

- No Scholar display count is treated as a corpus count.
- Duplicate manifestations are linked to a work family.
- Homonymous medical, physics, historical and unrelated records remain excluded.
- Under-review and unpublished works remain visible but are not represented as peer-reviewed findings.
- The existing nine canonical fibres remain unchanged.
- The working count is reproducible from the ledger rows.

## Phase 1 — source admission

### Admission statuses

| Status | Meaning | Canonical-list effect |
|---|---|---|
| `canonical-current` | Existing admitted source fibre | Already in canonical list |
| `admit-candidate` | Metadata and scope sufficiently verified for source registry | May enter candidate registry branch |
| `manifestation` | Version of an existing work family | Does not increase fibre count |
| `contextual-adjacent` | Relevant to trajectory but outside core loom for now | Retained outside canonical loom |
| `review-pending` | Identity, version, author or metadata still unresolved | Cannot enter canonical list |
| `under-review` | Manuscript submitted but not yet published | Source artefact only; no publication claim |
| `report/tool-output` | Institutional report, tool, DVD, resource or commissioned output | Separate source type |
| `exclude` | Unrelated, homonymous or outside declared scope | Excluded with reason |

### Admission rule

A row can be admitted as a source record only when its title, author list, source type, venue/repository, date and provenance are recoverable. Admission preserves the source contribution and its source-level boundary. Admission does not:

- make the work a canonical loom fibre;
- make an under-review item published;
- turn a report into a journal article;
- transfer a result into ESD;
- attribute DASHI synthesis to the original authors.

### Phase 1 tranche assignment

| Tranche | Scope | Existing prior art |
|---|---|---|
| T1 | OEF, online engagement, learning analytics, nudging | OEF/AI, feedback, support and online-engagement owners |
| T2 | Early childhood, family, child health, respectful methods | ecology-of-data, allyship, parental-fear and early-years owners |
| T3 | SoTL, pedagogy, knowledge transfer, institutional capability | student voice, agency, SoTL and governance owners |
| T4 | Reports, tools, DVDs, commissioned outputs and professional artefacts | source-type and manifestation machinery |
| T5 | Independent ESD/reciprocity comparison | Digital-ESD braid and context-transfer owners |

## Phase 2 — corpus-loom relation audit

### Relation types

The audit uses the existing cross-paper relation vocabulary:

- `suppliesVocabulary`;
- `scalesInterpretation`;
- `correctsExtractiveRisk`;
- `restoresEcologicalContext`;
- `suppliesCandidateHandles`;
- `addsObserverFibre`;
- `supportsCoDesignedEnactment`;
- `requiresEvidenceReturn`.

A relation is recorded as a DASHI cross-paper inference unless it is explicitly source-authored by the endpoint work.

### Relation audit matrix

| New-source cluster | Candidate relation | Existing owner/weld | Non-promotion boundary |
|---|---|---|---|
| OEF foundations and nudging | scales interpretation; supplies candidate handles | `CrossPaperDialecticalDevelopment`, OEF/AI and online-engagement owners | engagement or nudging does not prove learning, equity or causal success |
| Analytics, LMS and fatigue | corrects extractive risk; requires evidence return | `OEFAIFeedbackFormalisationFull`, `StudentVoiceEpistemicAgencyBridge` | aggregate analytics do not recover student meaning or authority |
| Online belonging and underrepresented learners | supports co-designed enactment; adds contextual conditions | student voice/support and governance owners | reach and confidence do not establish durable agency or outcomes |
| CHE and respectful family research | supplies vocabulary; corrects extractive risk | `InterpretiveCodingSystem`, ecology-of-data owner | respectful method is not automatically participant co-production |
| Early-childhood partnerships and knowledge transfer | supports co-designed enactment; adds stakeholder fibre | early-years stakeholder/agency owners | professional observation is not child experience |
| Parental/family ecology and active play | restores ecological context; adds observer fibre | parental-fear and ecology-of-data owners | parent accounts do not establish child outcomes or universal effects |
| SoTL and institutional pedagogy | supplies candidate handles; requires evidence return | student voice, agency and governance owners | module usefulness is not causal sector-wide impact |
| Reports, tools and DVDs | supplies implementation artefact | source-type and manifestation weld | an artefact is not a peer-reviewed empirical study |
| Under-review manuscripts | review-pending relation only | publication-governance owner | submission is not publication or validated result |
| ESD comparison | independent challenge/convergence/tension | Digital-ESD reciprocal braid | formal compatibility is not ESD intervention evidence |

### Phase 2 acceptance checks

- Every new relation has source-bound endpoints.
- Every relation has a claim register.
- Every relation has a non-promotion boundary.
- Existing nine-fibre relations remain unchanged.
- Manifestations do not create duplicate relation edges.
- ESD relations remain candidate-only until independent source review and context-transfer receipts exist.
- Reports and tools remain distinguishable from empirical papers.

## Deferred formalisation targets

The following are deliberately scheduled for the next tranche:

- source-family count and uniqueness lemmas;
- manifestation-to-fibre lineage lemmas;
- admission-status and unresolved-row blocking;
- source-claim/register preservation;
- old-nine-fibre projection preservation;
- observer-fibre separation;
- context-transfer admission;
- selective reopening after source revision.

## Review handoff

Phase 0–2 are ready for review as a controlled source inventory and relation audit. Phase 3 (independent ESD challenge) and Phase 4 (Agda formalisation) remain separate work packages.
