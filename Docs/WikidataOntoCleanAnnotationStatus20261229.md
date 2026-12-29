# Wikidata OntoClean annotation status — 2026-12-29

## Current result

The two browser receipts contain 200 individual typed rows:

| Receipt | Rows | Q-item rows in scope | Out of scope |
|---|---:|---:|---:|
| `wikidata-bhf-review-5.json` | 100 | 96 | 4 |
| `wikidata-bhf-review-6.json` | 100 | 0 | 100 |
| **Total** | **200** | **96** | **104** |

The second receipt is a `P366` query whose item identifiers are Lexeme forms (`L...`), so it is explicitly excluded from the physical Q-item OntoClean pilot. The four non-Q rows in receipt 5 are also routed to `outOfScope/nonQEntity`.

## Evidence discipline

Each row now has three independent evidence channels:

- `claimEvidenceBasis = sourceEvidence`: the pinned QLever response supports the returned Wikidata statement, including its item, property, and value IDs.
- `slotEvidenceBasis = labelHeuristic` only for the existing DASHI B/H/F coordinate heuristic; otherwise it is `annotationRequired`.
- `profileEvidenceBasis = annotationRequired`: no query row is treated as proof of `+R/-R/~R`, `+I/-I`, `+O/-O`, unity, or dependence.

The one existing B/H/F candidate in the Q-item batch is:

`Q1000371 personalization — P279 — Q11248500 user experience design`

Its `F` coordinate remains a proposal based on the returned label/property pattern. It is not yet a source-backed OntoClean role annotation.

## Kernel-facing state

`DASHI/Interop/ReviewFixturesGenerated.agda` contains all 200 rows as individual terms and computes:

- total rows: 200;
- in-scope Q-item rows: 96;
- out-of-scope rows: 104;
- claim rows with source receipts: 200;
- forbidden: 0;
- admissible/backbone: 0;
- residual: 0;
- unresolved: 200.

The final three counts are intentional. A QLever edge receipt is evidence that a statement exists; it is not evidence that the source or target has a particular OntoClean metaprofile.

## Guarino–Welty boundary

The OntoClean authority remains Nicola Guarino and Christopher A. Welty, “Evaluating Ontological Decisions with OntoClean”, *Communications of the ACM* 45(2), 2002, DOI `10.1145/503124.503150`.

OntoClean supplies the metaproperty semantics and subsumption constraints. DASHI supplies the B/H/F coordinate system, residual/reopening state, proposal-only governance, Q-scope guard, browser receipt format, and transport into Wikidata review rows. Those extensions are not presented as OntoClean terminology or as source-authority claims.

## What is now real

The world-facing wedge is no longer a paper-only proposal:

`QLever receipt → Q-scope guard → typed claim evidence → explicit profile gap → B/H/F review coordinate → proposal-only JSON → generated Agda fixture`

This is a reproducible, read-only ontology-audit pipeline. It can now accept source-backed metaprofiles without changing its schema or governance boundary.

## What remains for semantic closure

The next useful cut is small and manual:

1. choose a handful of Q-item pairs whose kind/role distinction is independently documented;
2. attach named source records for their OntoClean profiles;
3. instantiate the existing modal definitions and compute the matrix verdict;
4. attach the resulting proof witness to the same JSON row.

Only then should the unresolved count move into admissible or forbidden. Scaling the receipt before paying that profile-evidence obligation would increase coverage, not semantic certainty.


## Repository-local “world / GWB” correction

In this repository, **GWB means the George W. Bush SLR/SensibLaw tranche**, not Guarino–Welty.

The relevant prior art is:

- `DASHI/Interop/SLRGWBCandidateWorldProjectionExact.agda`;
- `DASHI/Interop/SLRGWBSourceRoleAttachmentExact.agda`;
- `DASHI/Interop/SLRGWBAmbiguityDirected100HopExact.agda`;
- `DASHI/Interop/SLRGWBExecutionRoadmapExact.agda`;
- `DASHI/Interop/GWBPetroleumIranContraAttributionBoundaryExact.agda`.

That GWB “world” is a **source-indexed candidate world** built from certified projection receipts: document/sentence candidates, sentence adjacency, source-family coordinates, provenance hashes, and retained residuals. Its existing firewalls explicitly prevent:

- certified sentences becoming canonical claims;
- adjacency becoming discourse or causal relation;
- source hashes becoming authority;
- Wikimedia or parser compatibility becoming semantic truth;
- candidate-world parity becoming historical truth;
- source-role attachment becoming identity or claim truth.

The `World` in `OntoCleanModalSemanticsFullClosureExact.agda` is instead a generic modal index for instantiation, identity, unity, and dependence predicates. It is **not yet the same object** as `GWBCandidateWorldBoundary`, and no same-object transport theorem currently connects them.

Accordingly, the honest cross-domain status is:

`OntoClean modal world` → semantic metaproperty evaluation: implemented as a separate carrier.

`GWB candidate world` → source/provenance/residual world construction: existing repo prior art, candidate-only.

`OntoClean ↔ GWB same-object weld` → open.

A future weld must preserve the GWB firewalls: a Wikidata/QLever receipt may attach provenance to a candidate claim, but it cannot thereby create a canonical claim, source authority, historical truth, or OntoClean metaprofile. The required bridge is therefore a provenance-preserving, consumer-indexed transport—not an identification of the two world types.


## Existing DASHI world-model layer

The repository also has a general world-model formalism, distinct from both carriers above:

- `DASHI/WorldModel/ActionConditionedWorldModelCore.agda` models state, candidate action sequences, rollouts, task energy, guard energy, dependency status, and authority/bridge gates. It deliberately does not treat a world model as `State → Future`.
- `DASHI/WorldModel/PredicateNormalWorldModelCore.agda` models observation → carrier → PNF → `Phi/Psi` → candidate actions → trajectory, with explicit proposal-only and no-truth-promotion boundaries.
- `DASHI/WorldModel/WorldModelFormalismBundle.agda` is the aggregate owner rather than a parallel model.
- `DASHI/Interop/SLRWorldModelSuiteConvergenceRoadmapExact.agda` assigns ownership across SensibLaw, ITIR-suite, TiRCorder, StatiBaker, DASHI, and SLR, and treats world constraints as an intersection fibre rather than a scalar score.

The correct four-layer picture is therefore:

`OntoClean modal semantics`
→ evaluates metaproperties of predicates across modal worlds;

`DASHI action-conditioned world model`
→ transports observations, normalized predicates, candidate actions, trajectories, dependencies, and promotion gates;

`SLR/SensibLaw CandidateWorldModel`
→ stores source-indexed candidate claims, relations, provenance, residuals, and review state;

`GWB tranche`
→ one source/document-world instance of that candidate-world machinery.

The missing Wikidata correspondence is consequently not one generic “world weld”. It needs two typed steps:

1. Wikidata receipt/profile evidence → a source-indexed candidate-world claim with provenance and residual state;
2. candidate claim → an OntoClean evaluation context, with explicit modal-world assumptions and no promotion from candidate status.

The existing world-model gates are useful here: QLever observation can produce a candidate claim and a proposed B/H/F coordinate, but neither the PNF/world-model proposal gate nor the GWB candidate-world receipt can create an OntoClean profile or semantic truth automatically.
