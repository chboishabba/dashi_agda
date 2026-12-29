# Manuscript and programme inventory

This is the editorial inventory for the clean collection. It deliberately
includes support and historical identities so that they are not mistaken for
papers. “Working” means a research body exists here but still carries an
explicit submission gap; it does not mean the mathematical claim is accepted.

## Current research-paper set

The files under `manuscripts/` are the only items currently treated as
candidate research bodies. Some are independent working papers or candidate
dossiers rather than submission-ready articles; each body states its status.

The files under `support/` are not papers. They are retained only to preserve
provenance, negative diagnostics, formal interfaces, or internal architecture.
The dashiCFD integration audit is an example of this category: it routes a
sibling implementation into the existing NS paper rather than manufacturing a
new manuscript.

| ID | Working title | Candidate body | Disposition | Primary source owner |
|---|---|---|---|---|
| 0 | Shared Margin Grammar | `support/paper-00-shared-margin-grammar.md` | support / historical antecedent | `Docs/papers/legacy/Paper0SubmissionDraft.md` |
| 1 | Periodic Navier–Stokes Signed-Commutator Reduction and Shared Analytic Frontier | `manuscripts/paper-01-navier-stokes.md` | live Clay-facing candidate | `Docs/papers/live/Paper1NavierStokesClayDraft.md` |
| 2a | DCHoTT Bridge and Finite GR Geometry | `support/paper-02a-finite-gr-antecedent.md` | historical antecedent | `Docs/papers/legacy/Paper2GRGeometryDraft.md` |
| 2b | Source-Preserving Dimensional Reduction and Einstein–Israel Geometry | `manuscripts/paper-02b-einstein-israel.md` | independent working manuscript | `Docs/papers/drafts/Paper2SourcePreservingEinsteinIsraelGeometry.md` |
| 3 | Four-dimensional quantum Yang–Mills existence, mass gap and local fields from the literal Wilson family | `manuscripts/paper-03-yang-mills.md` | live Clay-facing candidate | `Docs/papers/live/Paper3YangMillsClayDraft.md` |
| 4 | Physical Hilbert Space Construction Route | `support/paper-04-physical-hilbert.md` | support / satellite | `Docs/papers/legacy/Paper4PhysicalHilbertSkeleton.md` |
| 5 | Finite Prime-Lane DHR Reconstruction | `support/paper-05-dhr.md` | support / satellite | `Docs/papers/legacy/Paper5DHRSkeleton.md` |
| 6 | Matter, Yukawa, CKM, and Penguin | `support/paper-06-yukawa-ckm.md` | diagnostic support | `Docs/papers/legacy/Paper6MatterYukawaCKMSkeleton.md` |
| 7 | Terminal Composition and Blocker Map | `support/paper-07-terminal-composition.md` | internal architecture support; not a journal paper | `Docs/papers/legacy/Paper7TerminalCompositionDraft.md` |
| 8 | Closure Grammar, Jordan–von Neumann Recovery, and Controlled Consumers | `manuscripts/paper-08-closure-grammar.md` | formal-methods candidate; generic architecture alone is not a paper | `Docs/papers/live/Paper8UnificationDraft.md` |
| 9 | Exact CM Derivative Certificates from Modular Polynomial Slices | `manuscripts/paper-09-cm-certificates.md` | independent working manuscript | `Docs/papers/drafts/Paper9ExactCMModularJetCertificates.md` |
| 10 | Exact Cyclotomic Intertwiners for Finite Heisenberg Representations | `manuscripts/paper-10-cyclotomic-monster.md` | independent working manuscript | `Docs/papers/drafts/Paper10SignedCyclotomicMonsterDraft.md` |
| 11 | Global Compatibility, Constructive Recovery and Computational Resource Bounds | `manuscripts/paper-11-pnp.md` | later independent working manuscript | `Docs/papers/drafts/Paper11GlobalCompatibilityResourceBounds.md` |

## Separate non-numbered lineages

The historical integrated TOE manuscript, the directional arithmetic note, the
Eriksson–Balaban intake manuscript, and the Pleccative manuscript remain
separate lineages. They are not silently folded into numbered papers:

- `Docs/papers/drafts/PaperDraftWorkingFolder/Paper1_Manuscript.md`;
- `Docs/papers/ResidualDirectionalArithmeticManuscript20261206.md`;
- `Docs/papers/drafts/YangMillsClayTrackAuditManuscript.md`;
- `Docs/papers/PleccativeTrialecticDivisionWeld20261210.md`.

## New candidate/companion bodies

- `manuscripts/candidate-rh.md` — RH candidate dossier;
- `manuscripts/candidate-bsd.md` — BSD candidate dossier;
- `manuscripts/candidate-hodge.md` — Hodge candidate dossier;
- `manuscripts/companion-369-clay-variants.md` — bounded 369 companion.

These are intentionally not numbered Papers 12–15. They are dossiers or
companions, not journal papers, until their same-object, source, and generality
gates are paid.

## Final editorial disposition

The completed audit is recorded in
[`final-paper-slate.md`](final-paper-slate.md). It promotes the audited Agda
#1519 multirate waveguide-memory result and Lean #85 false-herald obstruction
to two standalone working papers. It keeps dashiBRAIN #7 and dashiRTX #6 as
conditional additions pending data, compilation, and baseline evidence. All
remaining PR-title candidates have an explicit satellite, support, or deferred
disposition in `other-paper-candidates.md`.

