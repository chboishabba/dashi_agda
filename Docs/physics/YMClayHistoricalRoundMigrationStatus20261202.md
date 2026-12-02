# Historical Round migration status — 2026-12-02

This is a repository-derived migration status report. It records the state of
the migration tooling and source graph; it is not a claim that every remaining
historical module has already been consolidated.

## Implemented control plane

The migration scripts now provide:

- package/declaration candidate extraction and exact body/signature evidence;
- reverse-consumer and import-cone worklists;
- static context analysis for opened names, aliases, `using` clauses, public
  re-exports, instances, operators, and transitive imported context;
- graph-driven discovery of all live historical-R components, independent of
  whether a reviewed mapping exists;
- bundle formation over historical-to-historical dependency closure;
- source-bearing, shared-structural, context-only, proof-cone, and orphan
  classifications;
- canonical-owner ranking and explicit mapping promotion only for exact,
  non-empty, unique evidence;
- checkpointed static import removal, generated mechanical repair, canonical
  rewrite, and consensus-rewrite stages;
- hash-checked rollback receipts for every source-editing stage;
- a fail-closed deletion gate requiring zero reverse consumers, no retained
  declarations/context, and a sanctioned verification receipt;
- synchronized JSON and Markdown roadmap receipts after every driver refresh.

The main orchestration surface is
`scripts/round_migration_driver.py`. It never invents theorem recipients,
extracts proof bodies without an owner, invokes Agda, or authorizes deletion.

## Current graph and completed work

The current discovery receipt contains 332 historical YM modules in 23 live
dependency bundles. The earlier closed historical-only tranche contains 342
files and has already been quarantined with receipts. Twelve previously
validated consensus rewrites are recorded.

The reviewed source-bundle plan contains four semantic bundles and six
source-bearing declarations. Three additional shared structural bundles are
tracked separately. The package/import plan contains 227 consumers and 654
historical import edges.

## What remains

The source-extraction executor is the remaining implementation boundary. The
current reports deliberately do not claim that it has run:

1. assign each live bundle to an existing canonical recipient, using direct
   consumers and downstream terminal routes as evidence;
2. extract each bundle's declarations and local type/import closure into that
   recipient, deduplicating against definitions already present there;
3. rewrite every reverse consumer and remove only the historical imports made
   redundant by that extraction;
4. run the affected Agda cones through the sanctioned external worker;
5. regenerate the graph and quarantine a historical module only after it has
   zero live importers and no unique declaration/context evidence.

The current fail-closed receipts therefore report zero newly authorized source
rewrites and zero deletion candidates. Those zeros mean “the executor has not
been authorized for an unambiguous bundle,” not “the graph has no migration
work.”

The remaining work is bundle-level migration, not 332 independent theorem
proofs. Ambiguous recipient selection, local closure extraction, and genuine
Agda failures must remain separate queues; a context or proof-cone failure must
not be relabeled as a missing theorem mapping.


## Repository-wide correction (same branch)

The counts above describe the YM candidate scope, not repository acceptance. Candidate selection may be scoped, but reverse consumers must be indexed across the active tree, including Core and other physics/mathematics programmes. The driver now emits separate repo-wide ledger and bundle reports while retaining the reviewed YM-specific files. The YM package/endpoint evidence does not certify non-YM declarations; missing evidence remains unresolved. The global reports have not yet been executed. Fresh quarantine application now recomputes reverse closure against the active tree before moving candidates.

Actual source migration: all 15 Round285 NS status/proof declarations are copied verbatim into the existing NS critical-cone Aristotle route owner, and the five indexed NS importers are rewired. The two YM Round140 status values are rehomed in the existing Balaban active-source discriminator, with explicit ProofLevel qualification; the shared Core consumer is rewired as well. Old source files remain unchanged pending complete importer scan and sanctioned Agda checks, so the staged copies are not a claim of completed deduplication. Round140's mathematical carrier still requires migration. No physical theorem is promoted. No CI was run.

Repository acceptance requires all source families and actual active PR/master consumers, reviewed declaration closure extraction, rewrites and kernel checks. Neither the YM counts nor this first cross-domain source cut close that objective.
