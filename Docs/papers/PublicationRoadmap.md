# DASHI Publication Roadmap

Date: `2026-06-14`
Declared surface level: `publication router`

This roadmap is the canonical planning surface for publication sequencing. It
does not promote any theorem, Clay claim, external authority claim, or peer
review status. It records how the current paper corpus should be prepared from
the repository's proof-first surfaces.

## Claim Boundary

The publication language for Clay-facing papers is:

```text
candidate proof package, internally DASHI/Agda-receipted where stated,
pending independent peer review, external authority review, and the applicable
Clay Mathematics Institute eligibility procedures.
```

The papers should avoid any language that implies Clay approval, solution
status, or acceptance unless the external review and Clay governance facts have
actually occurred.

## Current Corpus Decision

The old eight-paper plan has collapsed into a three-paper core plus support and
satellite tracks.

The current core is:

1. `Paper 3`: Yang-Mills Clay-facing candidate.
2. `Paper 1`: Navier-Stokes Clay-facing candidate.
3. `Paper 8`: closure grammar / formal architecture companion.

The remaining old paper lanes are not deleted. They are source material,
support examples, or later satellites unless a future router explicitly
promotes them.

## Priority 1: Paper 3, Yang-Mills

Live manuscript:

- `Docs/papers/live/Paper3YangMillsClayDraft.md`

Formal support:

- `DASHI/Papers/YangMills/TheoremInterface.agda`
- `Docs/papers/generated/core_papers_theorem_var_manifest.md`
- `Docs/support/live/SupportCompendium.md`

Reason for first priority:

- the narrative is the cleanest reviewer path: finite self-adjointness,
  domination, spectral margin, continuum transfer, no spectral pollution,
  reflection positivity, OS/Wightman reconstruction, and mass-gap assembly;
- the central scrutiny point is well localized: continuum transfer strong
  enough to preserve the vacuum-orthogonal gap;
- the current paper already has conservative authority-backed, non-promoting
  status language.

Required update before submission:

- make the finite lattice gap versus continuum physical mass gap distinction
  explicit in the introduction and in the transfer section;
- move the Mosco / norm-resolvent / no-spectral-pollution interface into a
  theorem-level statement with exact hypotheses;
- convert the `H3a` Balaban authority socket into an explicit intake chain:
  block-spin RG, Balaban 1988 Lemma 3 / cluster-expansion activity bound,
  polymer summability, Casimir suppression on the vacuum-orthogonal sector,
  trace-norm transfer, and Seiler compatibility;
- keep Option B, the DASHI-native polymer-bound rederivation, separated as a
  companion-paper target rather than as a hidden premise of the current draft;
- cite the generated theorem-variable manifest as a formal supplement, not as a
  substitute for the prose proof;
- keep the abstract, status box, formal-support appendix, and claim-boundary
  table aligned on candidate preprint language;
- keep terminal Clay promotion false until external governance changes.

Submission target state:

```text
independently readable mathematical physics preprint with a formal supplement.
```

## Priority 2: Paper 1, Navier-Stokes

Live manuscript:

- `Docs/papers/live/Paper1NavierStokesClayDraft.md`

Formal support:

- `DASHI/Papers/NavierStokes/TheoremInterface.agda`
- `DASHI/Papers/NavierStokes/TheoremInterfaceValidation.agda`
- `Docs/papers/generated/core_papers_theorem_var_manifest.md`
- `Docs/support/reference/NSAnalyticState.md`
- `Docs/support/reference/AgdaValidationTargets.md`

Reason for second priority:

- it is mathematically highest-stakes and likely to receive the harshest
  review;
- it must be self-contained as a PDE paper and must not depend on the reader
  accepting the unification architecture first;
- its primary burden is now sharply localized: P3 must pay the same-output
  between-partner residual on the literal compressed physical carrier, and the
  modern direct route still requires the cutoff-uniform R568
  `CommutatorOnlySpacetimeBudget568` producer;
- the downstream R572/R503 compiler chain is already constructed and should be
  presented as compiler infrastructure, not as evidence that R568 is solved.

Required update before submission:

- keep the main theorem conditional on R568 until a genuine source-written
  producer closes it;
- present `C_direct` / the integrated direct companion as constructed rather
  than as a missing object;
- expose the exact modern causal spine:
  `R104/R406 -> C_direct -> R568 -> R572 -> R503 -> critical barrier`;
- present the same-output Gram residual through R207/R209/R211 and state P3 as
  the local physical anti-alignment/separation producer frontier;
- retain R214 as a negative control showing constant shell width/localization
  alone does not pay same-output covariance;
- preserve the June `A1-A9` ESS/Abel-defect route and the Round62 Com/Schur
  route as dated historical/alternative strategies, with explicit statements
  of what they proved, what remained open, and why they were superseded as the
  primary Paper-1 route;
- keep `MathematicalStatus`, `StatementStatus`, and `CertificationStatus`
  separate, including the distinction between validation-root existence,
  workflow targeting, and an observed commit-specific Agda success receipt;
- update the generated theorem-variable manifest only after the canonical
  theorem interface stabilizes;
- keep the formal status box conservative: conditional reduction manuscript,
  not Clay resolution.

Submission target state:

```text
independently readable PDE preprint with exact same-object dependencies,
explicit open producer fields, historical provenance, and a formal supplement.
```

## Priority 3: Paper 8, Closure Grammar

Live manuscript:

- `Docs/papers/live/Paper8UnificationDraft.md`

Formal support:

- `DASHI/Papers/Unification/TheoremInterface.agda`
- `Docs/papers/generated/core_papers_theorem_var_manifest.md`
- `Docs/support/live/SupportCompendium.md`
- `Docs/support/reference/AgdaValidationTargets.md`
- `DASHI/DCHoTT/InterpretationAdapter.agda`
- `DASHI/DCHoTT/All.agda`
- `DASHI/Cubical/NavierStokesCandidate.agda`
- `DASHI/Cubical/YangMillsCandidate.agda`

Reason for third priority:

- it explains the receipt layer, theorem interfaces, fail-closed governance,
  Cubical/DCHoTT adapters, and consumer discipline;
- it is useful after Papers 1 and 3 exist as concrete anchors;
- published too early, it risks looking like a framework paper asking readers
  to trust the architecture before seeing the analytic proof claims.

Required update before submission:

- add the four-layer formal support story: receipt layer, theorem-interface
  layer, Cubical/DCHoTT adapter layer, controlled consumer layer;
- add a generated Paper 8 theorem-variable manifest once its interface is
  stable;
- describe wider lanes only as scoped consumers, examples, or satellites;
- keep terminal unification false unless the live `UCT.1-UCT.4` wall is
  actually promoted.

Submission target state:

```text
methods/architecture preprint explaining how DASHI proof receipts and paper
claim boundaries are governed.
```

## Old Eight-Paper Plan Mapping

| Old paper | Current role | Publication disposition |
| --- | --- | --- |
| Paper 1, NS | core Paper 1 | Clay-facing candidate; prepare now |
| Paper 2, GR bridge | support / later satellite | mine into Paper 8 and possible finite-geometry satellite |
| Paper 3, YM | core Paper 3 | Clay-facing candidate; prepare first |
| Paper 4, Hilbert/Stone | support / later satellite | operator or quantum-methods paper after core |
| Paper 5, DHR | support / later satellite | sector-reconstruction paper after YM context stabilizes |
| Paper 6, Yukawa/CKM | diagnostic support | do not publish as theorem paper yet |
| Paper 7, terminal composition | folded into Paper 8 | claim-boundary and governance material |
| Paper 8, unification | core Paper 8 | submit after Papers 1 and 3 are public drafts |

## Satellite Pipeline

Satellites should not block the core papers.

### Satellite A: Formal Receipt Architecture

Topic:

- DASHI fail-closed receipts, theorem interfaces, generated manifests,
  DCHoTT/Cubical adapters, and proof-first repository governance.

Trigger:

- after Paper 8 has a stable manifest and the core papers cite the formal
  supplement cleanly.

### Satellite B: Quantum / Operator / Avian Compass

Topic:

- finite quantum and operator surfaces, radical-pair or avian compass
  observation-quotient material, species+state quotient completion, bounded
  physical interpretation, and avian magnetoreception treated as perceptual
  quotient geometry rather than qualia geometry.

Trigger:

- after the core Clay-facing preprints are posted, so the project is not
  diluted by publishing consciousness-adjacent or biology-adjacent claims in
  the same first wave.

### Satellite B2: Observer Quotients / Transcript PNF / Phenomenal Non-Recovery

Topic:

- ITIR/SensibLaw-style PNF over qualitative-experience transcripts,
  observer-specific perceptual quotient surfaces, cross-observer projection
  defects, audit-bounded runtime PNF seams, multi-observer quotient fusion,
  avian magnetoreception as the best constrained extra-fibre example, and
  explicit non-recovery of phenomenal content.

Formal support:

- `DASHI/Interop/QualiaTranscriptPNFSemanticBridge.agda`
- `DASHI/Biology/ObserverPerceptualManifoldResidual.agda`
- `DASHI/Biology/AvianMagnetoreceptionExtraFibreBoundary.agda`
- `DASHI/Reasoning/MultiObserverScienceQuotientQualiaBridge.agda`
- `DASHI/Reasoning/ObserverQuotientCompleteStatement.agda`
- `Docs/papers/drafts/Paper8QualiaTranscriptPNFSectionDraft.md`

Trigger:

- after Paper 8 has introduced the closure grammar and after the Clay-facing
  preprints are already public. This lane may be cited as an example of
  fail-closed report-structure handling, but it should not be mixed into the
  first-wave NS/YM submissions.

Publication posture:

- this is the merged home for the former `Qualia / Observation Quotient`
  satellite. It should be framed as observer quotient reconstruction and
  phenomenal non-recovery, not as a consciousness solution.

### Satellite C: GR / Finite Geometry / DCHoTT

Topic:

- finite geometry, depth-closed conditions, DCHoTT interpretation adapters, and
  controlled non-promotion of continuum GR.
- BT/Perelman analogue boundaries: product-tree ball growth and entropy,
  Gaussian reduced-volume convergence as a discrete series, BT neck/JSJ
  analogue placement, and explicit false sockets for smooth Ricci flow,
  Perelman monotonicity, surgery, JSJ uniqueness, and Thurston geometrization.

Formal support:

- `DASHI/Physics/Closure/BTBallVolumeEntropyBoundary.agda`
- `DASHI/Physics/Closure/BTGaussianReducedVolumeBoundary.agda`
- `DASHI/Physics/Closure/BTNeckJSJGeometryAnalogueBoundary.agda`
- `DASHI/Physics/Closure/PerelmanRicciFlowAndGeometrizationBoundaryReceipt.agda`
- `scripts/perelman_bt_geometry_boundary_audit.py`

Trigger:

- after Paper 8, because it uses the closure grammar as its claim boundary.

### Satellite D: DHR / Sector Reconstruction

Topic:

- finite sector receipts, DHR/DR authority boundaries, and consumer behavior
  after quotient and completion.

Trigger:

- after the Yang-Mills paper's formal status stabilizes.

### Satellite E: Reserved / Merged

Topic:

- reserved. The former `Qualia / Observation Quotient` topic is merged into
  Satellite B2 so that transcript PNF, observer residuals, avian extra-fibre
  geometry, and phenomenal non-recovery are governed by one fail-closed paper.

Trigger:

- no independent trigger until a future router splits the merged observer
  quotient paper for a concrete venue reason.

## Integration Rule

The Clay-facing papers do not require preceding papers. They should each be
self-contained:

1. standard construction or setup;
2. exact obstruction or hard interface;
3. new reduction or closure mechanism;
4. explicit claim boundary and formal supplement pointer.

Paper 8 and the satellites may cite the core papers. The core papers should not
ask reviewers to first accept Paper 8.

## Immediate Work Queue

1. Update Paper 3 to submission-standard prose.
2. Finish Paper 1 modern proof-spine migration and certification receipt.
3. Continue P3 same-output physical separation proof search on the literal
   compressed partner carrier; if paid, construct R211 rather than a new
   residual API.
4. Prove/construct the R568 cutoff-uniform commutator-only spacetime producer;
   consume it through the existing R572/R503 chain.
5. Generate and cite theorem-variable manifests for all core papers after their
   canonical interfaces stabilize.
6. Update Paper 8 after Papers 1 and 3 stabilize.
7. Only then select one satellite, with `Quantum / Operator` preferred over
   `Observer Quotients / Transcript PNF / Phenomenal Non-Recovery`.

## Promotion Gates

Internal promotion requires:

- Agda typecheck of the relevant theorem interface;
- generated manifest freshness;
- exact paper status language;
- no terminal Clay or unification claim strengthened by prose.

External promotion requires:

- independent peer review;
- journal or equivalent external acceptance where relevant;
- the applicable Clay Mathematics Institute waiting and eligibility procedures.


## 20 November 2026 addendum — independent Paper 9 candidate

Paper 9, **Exact CM Derivative Certificates from Modular Polynomial Slices:
A Constructive Derivation and Verification of Chudnovsky-Type Series**, is
an independent computational mathematics working manuscript. Prepare now
in parallel with core Papers 1, 3 and 8; it is not a fourth Clay-facing
core paper and does not wait for physical or unification gates. Existing
core sequencing and satellite dependencies remain unchanged.

Working manuscript: `Docs/papers/drafts/Paper9ExactCMModularJetCertificates.md`.
Technical roadmap:
`Docs/roadmaps/ConstructiveConstantsAndKleinJCMMaxCut20261118.md`.
PR #1529, initial working manuscript commit 5ea80fe8729f8c421c7f369fc88b4b03582c7700.

Candidate contribution: two-slice local cubic modular jet extraction,
integer cyclic-norm recurrence, CM root isolation and reconstructive
rational certificates, using Chudnovsky as a worked example. No claim of
novelty of classical Chudnovsky, binary splitting, modular specialization
or general CM theory. Independent reproduction and prior-art comparison
are required before submission.

Complexity section reuses the existing classical execution-fibre,
recoverable-quotient and Karp-21 physical bit-cost infrastructure, with
separate quantum cost vocabulary; no P=NP, SAT hardness, quantum speedup
or physical-cost conclusion. Output coefficient slot count is not bit
complexity or peak memory. Measure operand sizes, primitive operations,
scratch, stack, peak payload/RSS, construction and verification costs.

Submission prerequisites: reproduce the exact committed scripts, generalize
the jet lemma and validate additional CM cases, prove bit-height and
time/space bounds in numeric level and input bitlength, benchmark against
established algorithms, and conduct external mathematics and novelty
review. Initial computational paper can use local SymPy/integer certificates;
native Bishop/Agda kernel supplement is optional for that paper but required
for any formal-verification claim. Paper 8 may cite Paper 9 after stabilization.


## 26 November 2026 addendum — revived Paper 2 and Paper 10 source supplement

Paper 2 returns as an independent working manuscript within the existing GR/DCHoTT satellite lane: [Source-Preserving Dimensional Reduction and Einstein–Israel Geometry](https://github.com/chboishabba/dashi_agda/blob/db4e6fdad79e91043fb5449f77e326cdc6c16c1b/Docs/papers/drafts/Paper2SourcePreservingEinsteinIsraelGeometry.md). Its historical finite-GR draft remains provenance and an independent formal bridge; no claim that the finite selected carrier is isomorphic to the continuum Hopf geometry. The new manuscript presents the periodic pure-tension AdS5 solution, direct Hopf seed, scalar coercivity and conditional nonlinear barriers, finite-box weak solve, normalizable AdS3 tensor tower and exact same-object discriminators. Source owner [#1554 P0AK–AO](https://github.com/chboishabba/dashi_agda/blob/7914ec131be930eb8baa237f3489930ec91c2d24/docs/c3-hopfion-abha-prior-art-maxcut-20261125.md). No terminal sourced GR, TOE, W4 or native kernel claim. Before submission: independent proof and literature review, full exhaustion/trace/error controls, reproducibility, and clear separation of initial constraints from full evolution.

Paper 10 remains an independent working candidate on #1545, mathematical consolidation #1217. Its [binary Leech supplement](https://github.com/chboishabba/dashi_agda/blob/ab583022e81b604556348648c221e5c39cd7d607/Docs/papers/drafts/Paper10SignedCyclotomicMonsterDraft.md) adds literal mod-two quadratic and central-extension BIDI geometry, selected lift correction and precise character obstructions; the original ternary ATLAS/Suzuki and actual Monster Hom frontier is unchanged. The binary chapter is not a proof of literal FLM modes or a physical Monster action.

Paper 8 receives a bounded realization case study, not a new closure pipeline or a discharge of UCT.1–UCT.4. Paper 4 may consume the weighted TT Hilbert and finite Weyl examples at their selected scope; Paper 5 may consume cocycle and sector transport as structural donors only. Paper 9 stays independent. Papers 1 and 3 retain existing standalone proof priorities. No Paper 11 created; reserve a gravity–moonshine satellite for a genuinely substantive operator/action correspondence and novelty audit. No change to three-core PDF generator, live corpus, existing publication order or promotion flags. Cross-PR references are custody pointers, not merged dependencies.


### Paper 2 AZ–BC update decision (26 November 2026)

Updated [Paper 2](https://github.com/chboishabba/dashi_agda/blob/2ef136631e542417832134e0400dd8c914b052f7/Docs/papers/drafts/Paper2SourcePreservingEinsteinIsraelGeometry.md) now: the selected symmetric-hyperbolic intrinsic wall reduction, conditional local analytic Einstein–Israel development, exact signed third-normal-jet identity and executed cubic normal residual table form a coherent, source-preserving advance worth recording in the working manuscript. [Paper 8](https://github.com/chboishabba/dashi_agda/blob/dc85139ffbf7acdad633deb9c7a7110734e6dcfe/Docs/papers/live/Paper8UnificationDraft.md) receives only a bounded cross-reference. No new paper, PDF regeneration, submission or promotion. Other papers deferred because BC does not pay their independent mathematical endpoints. Before submission-grade strengthening: independent reproduction and prior-art review, actual tangential mesh refinement of Gauss/Codazzi and bulk residuals, analytic overlap and normal remainder/radius control, global periodic closure and physical AdS boundary conditions for global claims, same-source matter/action and F8 only for the corresponding physical claims. Keep the local conditional analytic result distinct from sampled finite jets and from smooth sideways well-posedness. Existing publication order and core gates remain unchanged.
## 28 November 2026 — controlling paper-family correction

The [ten-family reconciliation](PaperFamilyReconciliation20261128.md) supersedes older proof-search priorities without deleting historical sequencing. Paper 1 R752/W2 universal positivity and R820–825 reserve are refuted; do not allocate further effort to proving those unrestricted inequalities. The repaired A/B frontier is actual trajectory, valid signed critical-time estimate and continuum continuation. C/D pinned original admission and unforced profile route are separate. Paper 3 retains source-native Route S and strong-route distinctions; the immediate source task is literal CMP102 nonflat H(s(Y0)) with enclosure, not finite pivot algebra or an asserted continuum gap. Paper 8 uses controlled same-object non-descent examples, not terminal promotion. Revived Paper 2 (#1554), Paper 9 and Paper 10 (#1546) are independent working manuscripts; preserve their owner branches and respective source gates. Historical Paper 4–7 status unchanged. Do not regenerate theorem manifests or claim kernel acceptance from documentation updates.
