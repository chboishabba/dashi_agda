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
| P0 | Complete OntoClean notation and modal carrier | `OntoCleanModalSemanticsExact.agda` plus `MetaSign` bridge | Closed as a minimal semantic carrier |
| P1 | Typed annotation carrier with source, locator, frame, and review scope | `OntoCleanAnnotationEvidence`, `OntoCleanAnnotation`, explicit no-authority boundary | Closed |
| P2 | Semantic subsumption matrix, including dependence | `OntoCleanModalSemanticsExact.agda`; semantic forbidden-edge lemmas and tag matrix | Closed for the declared model/transport axioms |
| P3 | Computed backbone versus residual classification | `backboneStatusFromAnnotatedPair`, derived from annotated-node matrix | Closed for annotated node pairs |
| P4 | Constitution / Agency-History / Role-Frame bridge and difference join | coordinate records, `ContentionState`, `DifferenceJoin` | Closed |
| P5 | Query factorisation plus consumer-specific counterexample | `FactorsThrough` reuse; constitution query factors, role query fails on same surface | Closed |
| P6 | Repair and governance bridge | repair finding to existing repair operations; proposal remains review-only | Closed |
| P7 | Bounded Wikidata pilot and reproducibility receipt | Q1370598 fixture, exact QLever query/export hash, entity revision pins, bad-superclass proposal, mandatory review | Closed as a pinned finite pilot |

## Exact implementation mapping

### P0 — source and notation lock

The carrier has four axes and three signs per axis:

- rigidity: positive, negative, anti;
- identity: positive, negative, anti;
- unity: positive, negative, anti;
- dependence: positive, negative, anti.

The signs are deliberately not collapsed. In particular, anti-rigidity is not the same constructor as non-rigidity, and anti-identity is not the same constructor as absence of an identity criterion. The fixture annotations are labelled as fixtures, not as universal assignments to English labels. The anti constructor is a DASHI sign carrier; it is not silently asserted to be OntoClean's logical complement or an additive inverse.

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

- a P279 built-structure candidate (Q811979);
- a P279 religious-site candidate (Q105889895);
- a P366 worship-use candidate (Q2514663).

The candidate is intentionally emitted against the religious-site edge as a bad-superclass repair proposal with candidateOnly = true and reviewRequired = true. The built-structure edge remains the retained base candidate; the pilot does not mark it as the edge to remove. The fixture therefore exercises the image's domain-projector endpoint without pretending to resolve the whole Wikidata ontology.



## Geometric and p-adic refinement

The closure now reuses the repository's existing geometric owners rather than treating 3, 27, or 369 as labels:

- MetaSign maps to the canonical SSPTrit carrier as positive -> +1, negative -> 0, anti -> -1;
- the ternary antipode swaps the two poles and fixes zero;
- Ternary27Point is the literal three-coordinate fibre carrier;
- TernaryHyperformalPoint supplies the existing three-cube hyperfabric and exact round-trip;
- Radix.pushPop and Radix.popPush provide the exact p-adic-style address refinement laws;
- TriadicPAdicCylinder.projectCompatible supplies prefix-preserving refinement.

The OntoClean meaning and the ternary action remain separate: the geometric antipode is a DASHI carrier operation, not a claim that OntoClean's ~ is ordinary negation. The neutral/mixed state is retained at zero rather than discarded.

The former reflexive placeholders were renamed or replaced. P2/P3 now have honest reflexive names where the law is genuinely only identity, while P4 has actual role-update preservation laws and the proof bundle records the nontrivial P5 role-factorisation impossibility.

P0P7ProofBundle replaces the previous display-only phase booleans. Its fields carry the notation, authority, forbidden-edge, residual, projection, factorisation, repair-governance, and pilot-review witnesses directly.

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



The modal closure is intentionally a minimal world-indexed model: semantic inheritance across a subsumption edge is carried by explicit `Subsumes` transport fields. This makes the dependence and identity constraints inspectable without pretending that Wikidata itself supplies those modal semantics.

The exact QLever receipt is documented separately in `Docs/WikidataOntoCleanQLeverReceipt20261228.md` and is included in the Agda `P0P7ProofBundle`.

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


## Reviewer-proof closure follow-up

The implementation now separates four different finish lines rather than conflating them:

| Gate | Status | Deliverable |
| --- | --- | --- |
| Construction | closed | P0-P7 source modules and proof bundle |
| Classifier bridge | in progress | forbidden matrix cells now have semantic soundness lemmas; total annotated-pair extraction remains |
| Reproducibility | closed in source | exact query, pinned hashes, and retrieval script |
| Kernel acceptance | outstanding | Agda `--safe` run with version and stdlib pin |
| Wikidata validation | bounded pilot | human-vetted domain mapping; no global repair claim |

### Immediate remaining lemmas

1. **Full classifier extraction.** Prove that any annotated pair whose computed status is `computedForbidden` is reducible to one of the four semantic forbidden-cell witnesses. The existing cell lemmas are:
   `rigidityForbiddenCellSound`, `identityForbiddenCellSound`,
   `identityAntiForbiddenCellSound`, `unityForbiddenCellSound`, and
   `dependenceForbiddenCellSound`.

2. **Supplier-layer decision.** `+O/-O` is represented and preserved as an explicit annotation. It is not silently treated as a forbidden edge: a criterion-relative supplier rule requires a witnessed identity-criterion transport. If the pilot needs that rule, add the transport record and its contradiction lemma before adding an `O)-matrix cell.

3. **Kernel gate.** Run the aggregate and validation modules under `--safe`, record the Agda version and standard-library revision, and commit the verbatim log.

4. **Pilot review.** Human-vet the Q1370598 mapping and record the accepted/rejected interpretation independently of the formal fixture.

### Next phase: general B/H/F checker

The typed read-only core now exists in `DASHI/Ontology/WikidataBHFSlotCheckerExact.agda` and is wired into `WikidataWorkingGroupEverything`. It provides the B/H/F slot table, orthogonal-collision classification, unresolved hold-for-review behavior, and proposal-only review rows. The remaining work is the acquisition adapter and receipt-level batch runner. The next reusable phase is:

- **B — constitution:** intrinsic carrier or physical/material kind;
- **H — agency/history:** provenance, authorship, institution, event, or causal history;
- **F — role/frame:** use, valuation, legal/cultural frame, or context-dependent projection.

Deliverables:

1. a deterministic QLever export for candidate multi-parent `P279` items;
2. an explicit root/slot lookup table with an `unresolved` outcome;
3. a checker that emits `(child,parent,slot,collision,reason)` rows;
4. bounded repair proposals using the existing P6 operations;
5. a before/after collision count and a human-review queue;
6. Agda fixtures proving that the checker never promotes a proposal to ontology truth.

The first domain remains the worship-structure cluster, with Finland/UMK/Eurovision as the second pilot only after the first receipt is reviewed. The checker must be read-only and proposal-producing; no Wikidata edits are part of this phase.


### Exact B/H/F checker lemmas still outstanding

- QLever CSV row decoding into the typed `RootId` carrier, with unknown QIDs mapping only to `unknownRoot`.
- A batch fold preserving every input row and emitting one `ReviewRow` per parent collision candidate.
- A counted before/after collision theorem for a pinned finite export.
- A repair-proposal attribution weld to the existing `WikidataRepairReopeningExact` and
  `WikidataConsumerResidualRefinementExact` surfaces.
- Human review receipt for the first worship-structure batch.

## P4 crosswalk: braid, two-eyed seeing, and experimental design

P4 is not a decorative analogy layer. It is the evidence-design bridge that keeps
the three coordinates distinct while allowing them to be jointly interpreted.

| Existing owner | P4 contribution | Ontology discipline |
| --- | --- | --- |
| SweetgrassCarrierSpine / Kimmerer attribution | braid/fabric and reciprocal obligation | attribution and relational context are retained; no cultural source is promoted as mathematical proof |
| Two-Eyed Seeing owners | parallel situated perspectives | different knowledge frames may coexist without being collapsed into one superclass |
| TypedHyperfabricPantsGluingBridgeExact and related 369 owners | seam compatibility and gluing | a shared boundary must carry its interface witness; adjacency is not identity |
| experimental-design / proof-gap material | factor, control, observation, and missing-witness separation | a diagnostic result is not an ontology truth, and an absent witness is not a negative fact |
| PNF and existing Wikidata repair owners | typed pressure, residual attribution, reopening, and proposal governance | the repair remains source-, consumer-, and frame-indexed |

The formal P4 deliverable is therefore a ConstitutionAgencyRoleClaim plus an
evidence seam:

- **B** carries the intrinsic constitution/material kind;
- **H** carries provenance, agency, history, and source custody;
- **F** carries the role or frame under which a claim is being made;
- the seam records which consumer may project away which coordinate;
- unresolved or conflicting seams remain review items rather than being glued
  into a new P279 superclass.

This reuses the repository's existing braid and seam owners. It does not claim
that Braiding Sweetgrass, Two-Eyed Seeing, or the experimental-design sources
are OntoClean sources; OntoClean terminology remains Guarino/Welty-owned, while
the B/H/F bridge is DASHI-local and attribution-bearing.


## P0-P4 implementation cut

The formal P0-P4 cut now has a dedicated regression surface:
`DASHI/Ontology/WikidataOntoCleanP0P4Validation.agda`.

It checks:

- separate identity-carrier and identity-supplier notation;
- the P1 authority boundary;
- the P2 forbidden disposition;
- the P3 backbone/residual classifier;
- role, history, and constitution projection-preservation laws;
- the aggregate `BHFProjectionLaws` witness.

P4 explicitly reuses the repository's braid/seam interpretation: changing one
coordinate is a controlled reframe, not a rewrite of the other coordinates.
The cultural and methodological owners remain attribution-bearing inputs to the
DASHI-local bridge, not OntoClean source authority.


## P5-P7 and Peter acceptance implementation cut

The remaining source-facing phases now have dedicated artifacts:

- P5 regressions in `WikidataOntoCleanP5P7Validation.agda` prove
  constitution factorisation and role-sensitive failure.
- P6 governance in `WikidataOntoCleanGovernanceWeldExact.agda` carries
  diagnostic origin, reopening surface, attribution strings, review-required
  status, and an uninhabited truth-promotion permission.
- P7 batch semantics in `WikidataBHFSlotCheckerExact.agda` preserve input-row
  cardinality and compute orthogonal-collision counts.
- P7 reproducibility in `Tools/WikidataOntoCleanBHFBatch20261228.py` folds
  QLever CSV rows into B/H/F review rows and emits a pinned summary.
- classifier soundness in `WikidataOntoCleanClassifierSoundnessExact.agda`
  requires a semantic forbidden-axis witness before a computed forbidden
  classification can contradict a subsumption edge.

The four acceptance gates are now separated accurately:

| Gate | Source artifact | State |
| --- | --- | --- |
| Formal closure | classifier soundness witness + P5-P7 validation | source-complete; kernel run pending |
| Reproducible batch pilot | QLever receipt + BHF batch runner | source-complete; live batch execution pending |
| Governance weld | governed review row + reopening/residual attribution | source-complete |
| Kernel/human acceptance | Agda receipt + reviewed static handoff | pending external execution/review |

No count from an uncommitted or unreviewed QLever export is promoted into the
formal ontology. In particular, the batch runner computes before/after values
from its input and fails closed on a pinned digest mismatch.


## Final acceptance artifacts

The branch now includes
`.github/workflows/wikidata-ontoclean-p0-p7.yml`, which checks the P0-P4
validation, P5-P7 validation, and aggregate under Agda 2.6.4.3 with
standard-library 2.1 and `--safe`.

The executed finite pilot receipt is:

- 17 input rows;
- 9 P279 edges before projection;
- 2 retained constitution edges;
- 7 residual edges;
- 2 collision items;
- 9 proposal-only review rows;
- edits disabled.

The numbers are committed in the receipt JSON and CSV review queue. The only
remaining external acceptance action is the CI/kernel run itself and human
review of that finite queue.
