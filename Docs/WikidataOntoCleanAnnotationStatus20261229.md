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
