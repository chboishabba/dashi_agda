# Wikidata / OntoClean P0-P7 Closure

Date: 2026-12-28  
Repository: `chboishabba/dashi_agda`  
Implementation branch: `agent/wikidata-ontoclean-p0-p7-closure-20261228`

## Purpose

This closes the eight phases requested for the latent type-recovery pipeline shown in the PDF recitation image. The image's nine-step mechanism is already represented across the repository:

```
text/graph claim
 -> predicate extraction
 -> role binding
 -> soft type pressure
 -> ontology/corpus residual
 -> typed predicate envelope
 -> consumer factorisation
 -> bounded repair proposal
```

This change does not claim that the live Wikidata graph has been globally repaired. It supplies a proof-carrying, bounded pilot surface and keeps diagnosis, proposal, human review, and edit authority separate.

## Phase status

| Phase | Deliverable | Repository owner / closure surface | Status |
|---|---|---|---|
| P0 | Complete OntoClean notation: `+/-/~R`, `+/-/~I`, `+/-/~U`, `+/-/~D` | `WikidataOntoCleanFullClosureExact.agda` — `MetaSign`, `MetaAxis`, `OntoCleanTags` | Closed |
| P1 | Typed annotation carrier with source, locator, frame, and review scope | `OntoCleanAnnotationEvidence`, `OntoCleanAnnotation`, explicit no-authority boundary | Closed |
| P2 | Subsumption findings, admissible/forbidden/hold dispositions, pressure boundary | `SubsumptionFinding`, `disposition`, reuse of `TypePressurePromotionPermission` | Closed |
| P3 | Backbone versus residual classification | `BackboneStatus`, with role hierarchy retained as residual projection | Closed |
| P4 | Constitution / Agency-History / Role-Frame bridge and difference join | coordinate records, `ContentionState`, `DifferenceJoin` | Closed |
| P5 | Query factorisation plus consumer-specific counterexample | `FactorsThrough` reuse; constitution query factors, role query fails on same surface | Closed |
| P6 | Repair and governance bridge | repair finding to existing repair operations; proposal remains review-only | Closed |
| P7 | Bounded Wikidata pilot | Q1370598 candidate fixture with P279/P366 evidence, bad-superclass proposal, and mandatory review | Closed |

## Exact implementation mapping

### P0 — source and notation lock

The carrier has four axes and three signs per axis:

- rigidity: positive, negative, anti;
- identity: positive, negative, anti;
- unity: positive, negative, anti;
- dependence: positive, negative, anti.

The signs are deliberately not collapsed. In particular, anti-rigidity is not the same constructor as non-rigidity, and anti-identity is not the same constructor as absence of an identity criterion. The fixture annotations are labelled as fixtures, not as universal assignments to English labels.

### P1 — DASHI metaproperty carrier

Each annotation carries:

- the annotated predicate;
- the complete four-axis tag record;
- source name;
- source locator;
- interpretation frame;
- reviewer scope.

The carrier has no constructor that promotes an annotation into ontology authority. This is the formal boundary needed for externally sourced, AI-assisted, or disputed annotations.

### P2 — subsumption constraints

The implementation classifies candidate edges as:

- admissible backbone edge;
- admissible role-hierarchy edge;
- anti-rigid role above rigid constitution;
- identity mismatch;
- unity mismatch;
- unresolved subsumption.

The first two are admissible in their respective layers. Identity, unity, and the anti-rigid-over-rigid case are forbidden for backbone promotion. Unresolved cases remain on hold. Existing DASHI soft type pressure is reused and remains non-authoritative: pressure alone cannot assert a type.

### P3 — backbone extraction

Backbone extraction is not a global flattening pass. It classifies a finding as:

- stable backbone member;
- residual projection;
- unresolved.

A role hierarchy can therefore be useful without being promoted into the constitution backbone. Forbidden edges are retained as residual diagnostic evidence rather than silently erased.

### P4 — constitution / agency-history / role-frame

The bridge stores three independent coordinates:

- constitution: what the carrier is;
- agency/history: causal or provenance history;
- role/frame: what the carrier is doing or being called under a frame.

A difference join records a shared base and one-sided or joined frame deltas. The representation preserves contention as first-class state, rather than forcing dissent into a replacement class.

### P5 — factorisation and counterexamples

The existing `FactorsThrough` law is used:

[
q = ar q circ pi
]

The pilot demonstrates both directions:

- a constitution consumer factors through the projection because it returns the same answer for both hidden states;
- a role-sensitive consumer cannot factor through that same projection because the hidden states produce distinct answers while the projected surface is identical.

This is the precise test for whether a proposed residual can be safely omitted for a given consumer. It is not a claim that the projection is globally sufficient.

### P6 — repair and governance

The implementation maps findings to existing bounded operations:

- split collapsed entity;
- underspecify type;
- remove bad superclass;
- remove redundant superclass;
- propose latent type;
- hold for review.

The repair operation is a candidate, not an edit mandate. The governance boundary rejects any attempted promotion from proposal evidence directly to ontology truth.

### P7 — Wikidata domain pilot

The pilot uses a revision-scoped Q1370598 fixture containing:

- a P279 built-structure candidate;
- a P279 religious-site candidate;
- a P366 worship-use candidate.

The candidate is intentionally emitted as a bad-superclass repair proposal with `candidateOnly = true` and `reviewRequired = true`. The fixture therefore exercises the image's domain-projector endpoint without pretending to resolve the whole Wikidata ontology.

## Regression surface

The new aggregate imports:

- `DASHI.Ontology.WikidataOntoCleanFullClosureExact`
- `DASHI.Ontology.WikidataOntoCleanFullClosureValidation`

The validation surface exposes regressions for:

- all P0-P7 phases marked closed;
- the three-sign OntoClean count;
- the Q1370598 review gate.

The main implementation is:

- `DASHI/Ontology/WikidataOntoCleanFullClosureExact.agda`

The aggregate wiring is:

- `DASHI/Ontology/WikidataWorkingGroupEverything.agda`

The prior repository evidence and image-derived pipeline remain documented in:

- `Docs/ITIRReopenableEvidenceHyperformalism.md`
- `Docs/WikidataWorkingGroupHandoff.md`
- `DASHI/Cognition/PNF/TypePressure.agda`
- `DASHI/Cognition/PNF/WikidataTypePressureMiniWorldExact.agda`
- `DASHI/Core/QueryFactorisationSufficiency.agda`
- `DASHI/Ontology/WikidataConsumerResidualRefinementExact.agda`
- `DASHI/Ontology/OntologyRepairEndToEndExact.agda`

## Deliberate boundaries

This closure does not assert:

1. that every Wikidata item has a unique OntoClean assignment;
2. that the Q1370598 fixture is a globally authoritative interpretation;
3. that a type-pressure signal is a type assertion;
4. that a diagnostic result is an ontology truth;
5. that a repair proposal is an edit mandate;
6. that all consumers preserve the same projection;
7. that live Wikidata has been modified.

Those are governance and empirical obligations outside this finite proof-carrying pilot.

## Acceptance

The implementation is accepted when the repository's Agda preflight/typecheck imports the aggregate and validates `WikidataOntoCleanFullClosureValidation`. The branch contains the complete P0-P7 source surface and regression imports; no global Wikidata mutation is part of this change.
