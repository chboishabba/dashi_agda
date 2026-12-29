# Other possible journal contributions found in the PR titles

This is the result of the 2026-12-16 title-only review of all Agda and Lean
PRs. It answers a narrower question than the main manuscript inventory:
whether the PR history suggests an independent research contribution not
already covered by Papers 1–11. A title is evidence for triage only. No item
below is promoted to a paper until its source body supplies a precise result,
prior-art comparison, reproducible evidence, and a defensible scope.

## Highest-priority body audits

| PR | Repository | Title signal | Possible contribution | First disposition |
|---|---|---|---|---|
| [#1478](https://github.com/chboishabba/dashi_agda/pull/1478) | Agda | Analytic `j` × tetration; local Koenigs and winding-one proof | A focused complex-dynamics/analytic paper if the local theorem is genuinely new and stated independently of the TOE vocabulary | audit as standalone candidate |
| [#1582](https://github.com/chboishabba/dashi_agda/pull/1582) | Agda | Loewner multi-slit geometry and signed phase transport | A possible geometric-function-theory result, subject to isolating the Loewner theorem from repository-specific terminology | audit as standalone candidate |
| [dashiBRAIN #7](https://github.com/chboishabba/dashiBRAIN/pull/7) | dashiBRAIN | MaleCNS structure/function benchmark with exact identity receipts and held-out latent evaluation | A possible computational-neurobiology/methods article with real replication and source-data gates | audit as independent candidate |
| [#1485](https://github.com/chboishabba/dashi_agda/pull/1485) and [Lean #106](https://github.com/chboishabba/dashi_lean4/pull/106) | both | Kakeya finite-incidence inequalities with a formal proof cut | A formalized finite incidence result or benchmark; not a Kakeya solution unless the exact theorem is stronger than the standard finite inequality | audit as formalization/benchmark candidate |
| [#1583](https://github.com/chboishabba/dashi_agda/pull/1583) | Agda | Exact geometric and spectral Sudoku solver | Potential computational/formal-methods paper only if it contains a general algorithmic theorem or reproducible benchmark beyond a solver implementation | audit; otherwise software support |
| [#1519](https://github.com/chboishabba/dashi_agda/pull/1519) | Agda | Multirate waveguide-memory energy and coupled periodic contraction | Possible applied-analysis/control contribution if the contraction theorem and model are independently meaningful | audit as applied-math candidate |
| [dashiCFD #3](https://github.com/chboishabba/dashiCFD/pull/3) / [#4](https://github.com/chboishabba/dashiCFD/pull/4) | dashiCFD | Sparse vortex-atom extraction and reduced free-surface hull/wake producer | Existing NS work may gain a useful sparse producer, physical diagnostic, or free-surface control; the research question is integration into the NS source, not a duplicate CFD paper | audit for Paper 1/NS companion integration |
| [#1105](https://github.com/chboishabba/dashi_agda/pull/1105) | Agda | Finite-field atlas and Monster-derived primitive GF729 recognition | Possible computational-algebra note if the recognition result, algorithm, and comparison data are explicit; otherwise a Paper 10/369 satellite | audit for standalone versus satellite |
| [#1472](https://github.com/chboishabba/dashi_agda/pull/1472) | Agda | Moonshine Coxeter relator cut and constructive `V^natural` transport | Possible Moonshine/VOA paper, but likely a focused Paper 10 satellite unless it proves an independent theorem | audit for independent theorem |
| [#1053](https://github.com/chboishabba/dashi_agda/pull/1053) and [Lean #25](https://github.com/chboishabba/dashi_lean4/pull/25) | both | Exact Ogg address to SSP15 lane | Possible computational number-theory/Moonshine note if the correspondence is mathematically defined and not merely a repository codec | audit for independent theorem |
| [#874](https://github.com/chboishabba/dashi_agda/pull/874) | Agda | Concrete Gödel diagonal arithmetic codec | Possible logic/complexity note if it states a new representability or resource theorem; otherwise a Paper 11 support result | audit theorem and novelty |
| [Lean #83](https://github.com/chboishabba/dashi_lean4/pull/83) | Lean | Typed observation projection and noninterference formal core | Possible formal-methods/security paper if the noninterference theorem and threat model are independent of DASHI governance language | audit as formal-methods candidate |
| [Lean #85](https://github.com/chboishabba/dashi_lean4/pull/85) | Lean | Dirac transport to fermionic Fock parity with a false-herald obstruction | Possible mathematical-physics/formalization note if the transport and obstruction are precise and source-attributed | audit as satellite or standalone |
| [Lean #86](https://github.com/chboishabba/dashi_lean4/pull/86) | Lean | CP¹ CW/singular-sphere and exotic-space consumers | Possible formal-topology note if it contributes a reusable verified construction rather than application plumbing | audit as formalization candidate |
| [dashiRTX #6](https://github.com/chboishabba/dashiRTX/pull/6) | dashiRTX | Geometric transport compilation and observer-directed radiance representations | A possible graphics/optics-methods article with exact finite charts and native transport, subject to compiled validation and prior-art comparison | audit as independent candidate |

## Likely satellites, not new papers

These titles look substantive but are already naturally owned by an existing
paper or candidate dossier: YM restoration/Wilson titles (#1503, #1544,
#1536); NS signed geometry and energy transport (#1234, #1384, Lean #109 and
#123); BSD/Kummer/Selmer titles (#1500, Lean #27, #39, #107, #131); Hodge
cycle titles (Lean #10, #40, #110); RH/Moonshine arithmetic titles (#1026,
#1140, #1472, #1533); Monster/Heisenberg/character titles (#1250, #1545,
Lean #1, #6, #47); and X369/369 transport titles (#1526, #1594, Lean #128,
#132). These should enrich an existing manuscript or the 369 crosswalk before
any new title is proposed.

## Excluded by the journal screen

Rollups, endpoint roadmaps, source catalogues, integration/adaptor PRs,
non-promotion ledgers, worker or branch-management material, and titles whose
main content is a governance or speculative programme are not paper
contributions. This includes the many TOE/portfolio/maximum-cut aggregation
PRs, regardless of how mathematical the title sounds. Astrology, reputation,
legal, finance, and general ontology PRs likewise remain outside the research
paper collection unless a separate, source-backed research result is found.

## Audit method and completion state

The highest-priority rows were checked against their actual source bodies,
changed-file manifests, formal owners, PR descriptions, results,
reproducibility status, prior-art requirements, and limitations. The completed
decisions are below; no new paper is minted from a title alone. The final
active slate is in [`final-paper-slate.md`](final-paper-slate.md).

## Completed body-audit disposition

The body review is now complete for the highest-priority rows. The final paper
slate is recorded in [`final-paper-slate.md`](final-paper-slate.md). The
decisions are:

| Audited row | Final disposition |
|---|---|
| Agda #1478 | Keep as a research lead; do not promote until explicit local Koenigs novelty and prior art are established. |
| Agda #1582 | Keep as a Loewner/pleccative research lead; no standalone paper until one independent theorem is extracted from the conditional transport. |
| dashiBRAIN #7 | Conditional independent paper; data provenance, split/replication, nulls, and literature baselines remain open. |
| Agda #1485 / Lean #106 | Formal finite-incidence support; not a Kakeya paper or Clay result. |
| Agda #1583 | Exact solver/formal support; no general algorithmic theorem or benchmark yet. |
| Agda #1519 | Promoted to active standalone paper: exact multirate energy accounting and periodic contraction in the restricted model. |
| dashiCFD #3/#4 | Feed Paper 1 and its physical diagnostics; no duplicate CFD paper. |
| Agda #1105 | Fold into Paper 10/369 unless a separate recognition algorithm is later demonstrated. |
| Agda #1472 | Fold into Paper 10 as a Moonshine/VOA satellite. |
| Agda #1053 / Lean #25 | Fold into Paper 10/369 as the Ogg/SSP15 correspondence satellite. |
| Agda #874 | Support Paper 11; no independent representability or resource theorem identified. |
| Lean #83 | Formal-methods lead only; threat model and independent novelty remain unspecified. |
| Lean #85 | Promoted to active standalone paper: exact finite Fock/parity false-herald obstruction. |
| Lean #86 | Hodge/formal-topology support; universal or reusable theorem remains open. |
| dashiRTX #6 | Conditional independent paper; compiled/native validation and baseline comparison remain open. |

The remaining PR families listed under “Likely satellites” remain attached to
their existing paper or dossier owners. No additional paper is created merely
because a branch, PR, Round number, or sibling repository exists.

## Sibling `dashi*` repositories

The sibling scan covered the repositories with live GitHub remotes under
`../`: dashiBRAIN (11 PRs), dashiCFD (3), dashiCORE (8), dashiQ (3), dashiRTX
(6), dashiTRADE (3), dashifine (88), and dashitest (7). The local
`dashiCORE_*` directories and `dashi-c3e11c` are worktree/snapshot surfaces,
not additional research repositories.

The important result is that the Agda formalism already overlaps the major
domains:

| Sibling | Existing Agda/formal owner | Paper decision from title scan |
|---|---|---|
| dashiBRAIN | `DASHI/Core/HemibrainRunCertificates.agda`, `DASHI/Programmes/Brain*`, and the BrainIT/Hemibrain bridge notes | #3 nonlinear sparsity/CSP geometry and #7 MaleCNS benchmark are possible biology/computational-methods candidates; otherwise Paper 8 support or a bounded empirical companion |
| dashiCFD | `Docs/bridges/NSFilamentFining.md`, NS analytic sources, and Paper 1 owners | #3 sparse vortex extraction and #4 free-surface hull/wake should be audited as NS integrations: identify what they add to the existing NS source/formal chain and plug in the useful producer, bound, or negative control; do not split them into a new Clay paper merely because they live in another repo |
| dashiCORE | shared carrier/kernel/defect primitives, `DASHI/Analysis/GeometricFourier*`, and portable-kernel surfaces | #3 parity/semantic commutation and #5–#8 native shader routes could support a formal-methods/systems paper only with a semantic-preservation or benchmark result; the core definitions alone are Paper 8 support |
| dashiQ | `DASHI/Promotion/FiniteQutritDiracAdapter.agda`, `FiniteTernaryQuantumCircuitAdapter.agda`, Heisenberg/Fock surfaces, and the quantum bridge notes | no independent PR-title paper found; current material is a Paper 2b/8/10 satellite unless the typed quantum semantics and a reproducible result are isolated |
| dashiRTX | geometric Fourier, observer-conditioned transport, and `RTXFiniteVisibilityFrontier` owner surfaces | #6 geometric transport/radiance is a possible graphics paper; #5 game-engine integration and #3–#4 codec receipts are implementation/support until a general theorem or benchmark is identified |
| dashiTRADE | kernel/quotient and permission-gate formal surfaces in the shared tree | no journal contribution from the three PR titles; shadow-only policy and market-runtime material remain application infrastructure |
| dashifine | `DASHI/Graph/DashifineTextGraphs*`, `DASHI/Control/DashifineMultiscaleAgent*`, and the formal Agda/Lean mirrors | the 4D slice, anisotropic-field, hydrogenic-spectrum, and kernel-ridge work could form one applied-methods paper only if the controlled benchmark and novelty are established; current PR history is mostly implementation increments |
| dashitest | mirrored codec, compression, and trading experiments with links back to dashiQ/dashifine | no independent paper title; keep as experiment/reproducibility support |

Thus the sibling repositories add a small number of body-audit candidates, not
eight more papers. The formal matching is useful evidence of implementation
coverage, but formal reuse is not by itself a publishable contribution.
