# Papers Index

Date: `2026-06-14`
Declared surface level: `router`

This directory separates the paper-family materials by role so a reader does
not have to infer manuscript status from filenames alone.

## Subdirectories

- `live/`: the active paper manuscripts only
- `drafts/`: working drafts, section drafts, clay targets, and manuscript prep surfaces
- `legacy/`: older paper lanes and paper-specific support material kept mainly
  for provenance, source mining, or historical readiness context

## Current Live Corpus

- `live/Paper1NavierStokesClayDraft.md`
- `live/Paper3YangMillsClayDraft.md`
- `live/Paper8UnificationDraft.md`

The publication sequencing and old-eight-paper-to-current-corpus mapping are
tracked in:

- `PublicationRoadmap.md`

The current Paper-1 A/B/C/D nomenclature, transfer firewalls, periodic-B proof
priority, and historical status of the same-output Gram/P3 attempt are frozen in:

- `NSFourLanePublicationAddendum20260915.md`

The dated addendum is a current control overlay; it does not delete the older
publication roadmap or its historical sequencing record.

Shared live paper support has moved to:

- `../support/live/SupportCompendium.md`
- `../support/live/PaperCommonCitationLedger.md`
- `../support/live/PaperCommonNotationGlossary.md`

## Paper 8 Draft Support

The transcript-PNF / qualia boundary lane is Paper 8 support material only. It
records how ITIR/SensibLaw-style PNF over qualitative transcripts can constrain
public report structure without recovering phenomenal content:

- `drafts/Paper8QualiaTranscriptPNFSectionDraft.md`
- `../../DASHI/Interop/QualiaTranscriptPNFSemanticBridge.agda`
- `../../DASHI/Biology/ObserverPerceptualManifoldResidual.agda`

These surfaces are not inputs to the Paper 1 or Paper 3 Clay-facing
submissions.

The BT/Perelman finite-geometry lane is also Paper 8 or later satellite
support. It records constructible Bruhat-Tits product-tree formulas and
fail-closed Perelman/geometrization authority sockets:

- `../../DASHI/Physics/Closure/BTBallVolumeEntropyBoundary.agda`
- `../../DASHI/Physics/Closure/BTGaussianReducedVolumeBoundary.agda`
- `../../DASHI/Physics/Closure/BTNeckJSJGeometryAnalogueBoundary.agda`
- `../../DASHI/Physics/Closure/PerelmanRicciFlowAndGeometrizationBoundaryReceipt.agda`

These surfaces do not prove smooth Ricci flow, Perelman monotonicity, JSJ
decomposition, Thurston geometrization, or any Clay claim.

## Proof-Support Entry Points

For theorem-interface, adapter, and manifest lookups, start from the shared
support layer rather than browsing historical receipts:

- `../support/reference/AgdaValidationTargets.md`: canonical Agda frontier
  modules and aggregate check policy
- `../support/live/SupportCompendium.md`: paper-facing support synthesis,
  including theorem interfaces, adapters, and manifests
- `generated/core_papers_theorem_var_manifest.md`: generated Paper 1/Paper 3/Paper 8
  theorem-to-Agda variable map
- `generated/core_papers_theorem_var_manifest.json` and `.tsv`: machine
  readable forms of the same map

The older `generated/paper1_paper3_theorem_var_manifest.*` files are retained
as compatibility aliases while downstream references migrate to the core-paper
name.

Status wording for these surfaces is deliberately conservative: they describe
candidate proof packages that may be internally Agda-receipted/typechecked, but
remain pending peer review, external authority checks, and external acceptance.
They do not assert that any Clay problem has been solved.

## TeX/PDF Rendering

The current live core drafts render through:

```text
python scripts/render_core_paper_pdfs.py
```

The command reads `live/Paper1NavierStokesClayDraft.md`,
`live/Paper3YangMillsClayDraft.md`, and `live/Paper8UnificationDraft.md`, then
emits `.tex`, `.bib`, and `.pdf` artifacts under `build/papers/`. It uses
`latexmk -xelatex` and the shared citation ledger as the bibliography source.

## Submission Metadata Draft

Suggested arXiv primary classifications:

| Paper | Primary class | Secondary classes |
| --- | --- | --- |
| Paper 1, Navier-Stokes | `math.AP` | `35Q30`, `math-ph` |
| Paper 3, Yang-Mills | `math-ph` | `81T13`, `81T08`, `math.SP` |
| Paper 8, closure architecture | `math.LO` or `cs.LO` | `math.CT`, `math-ph` |

Everything else under `papers/` is support, draft, or legacy material unless a
later router explicitly promotes it.


## Independent working manuscript — Paper 9 (20 November 2026)

- `drafts/Paper9ExactCMModularJetCertificates.md`: Exact CM Derivative
  Certificates from Modular Polynomial Slices (math.NT; math.NA, cs.SC).

This is an independent computational mathematics candidate, prepared in
parallel with the three live core drafts; not yet promoted to the live
submission corpus. See the Publication Roadmap addendum and the constructive
constants technical roadmap. No change to the three-core PDF generator,
Clay claim flags, or generated satellite index is intended. Exact local
SymPy/integer reproduction, complexity review, prior-art comparison and
additional CM cases are required before submission; native kernel claims
remain separate.


## 26 November 2026 working manuscripts — Papers 2 and 10

- [Paper 2: Source-Preserving Dimensional Reduction and Einstein–Israel Geometry](https://github.com/chboishabba/dashi_agda/blob/db4e6fdad79e91043fb5449f77e326cdc6c16c1b/Docs/papers/drafts/Paper2SourcePreservingEinsteinIsraelGeometry.md) revives the existing GR satellite as a working manuscript on #1554. The legacy DCHoTT/finite GR source remains unchanged.
- [Paper 10: Exact cyclotomic intertwiners for finite Heisenberg representations](https://github.com/chboishabba/dashi_agda/blob/ab583022e81b604556348648c221e5c39cd7d607/Docs/papers/drafts/Paper10SignedCyclotomicMonsterDraft.md) on #1545 retains its ternary Monster normalizer focus and adds a binary Leech central-extension comparison. Mathematical consolidation remains #1217.

Neither is promoted into the live core corpus. See PublicationRoadmap.md for dependencies, acceptance and scope. Paper 9 stays independent; no new Paper 11, PDF generation, Clay or terminal unification promotion.
## 28 November 2026 — paper-family reconciliation

See [PaperFamilyReconciliation20261128.md](PaperFamilyReconciliation20261128.md) for all ten numbered families and pinned owner drafts. Independent working manuscripts now include revived Paper 2 (#1554), Paper 9 and Paper 10 (#1546, Paper 10 mathematical owner TOE #1217). The historical Paper 2 and Papers 4–7 remain support. The three live core papers, renderer and generated satellite index stay unchanged in scope. The older #1529 Paper 9 pointer is historical; use the #1546 owner draft. Current source claims and proof acceptance are separate.
