# Dashboard Plan

## YM historical-R migration automation (active 2026-11-29)

The migration lifecycle is automated through static dependency/context
analysis, hash-bound repairs and rewrites, bounded LSP preflight, current-source
orphan discovery, and a fail-closed quarantine gate. The next incomplete
milestone is semantic recipient assignment for the remaining declaration rows;
these are not to be treated as blind import-removal or proof-search work.

Current authoritative surfaces:

- `scripts/round_migration_driver.py --auto`
- `.dashi/round-stranded/ym-migration-plan.json`
- `.dashi/round-stranded/ym-migration-reconciliation.json`
- `Docs/physics/YMClayHistoricalRoundMigrationRoadmap20261128.md`

The symbol-owner index is generated at
`.dashi/round-stranded/ym-migration-symbol-index.json`; its stat-based cache
is `.dashi/round-stranded/ym-symbol-owner-cache.json`. Same-name candidates
remain non-authoritative until exact body/signature or reviewed bundle evidence
exists.
Complete unique-owner imports are additionally processed by
`scripts/round_migration_consensus.py`: it performs a hash-checked,
one-import-at-a-time rewrite, reruns the virtual-environment LSP, and restores
the checkpoint on any new diagnostic. Kernel Agda and deletion remain separate
gates.
Unresolved shared structural bundles are scanned by
`scripts/round_migration_bundle_owner_scan.py`; a no-owner result is recorded
as evidence and never converted into an invented canonical recipient.

## Semantic naming migration (active 2026-11-23)

The Wilson Yang–Mills pilot is being migrated from historical `RoundNNN` names
to term-appropriate semantic names. The authoritative mapping is
`config/semantic-name-registry.json`; active names have no compatibility aliases,
while historical round numbers remain recoverable in the registry and archive
documentation. After the pilot is validated, extend the same staged registry
process across the remaining Agda and Lean mirrors, resolving filename and
symbol collisions explicitly before each batch.

The repository-wide inventory is recorded in
`Docs/SemanticNamingInventory20261123.md`. The next incomplete milestone is a
bounded non-YM family with a curated semantic vocabulary; broad Physics and
long acquisition chains remain collision-audited work, not mechanical digit
stripping.

## Phase
Stage C canonical bridge hardening complete; physics-closure execution checklist activated (active 2026-03-12).

## Current Milestone (2026-03-12)
Execute the canonical physics-closure chain in strict order:
`ProjectionDefectSplitForcesParallelogram`
→ `ContractionForcesQuadraticStrong`
→ `ContractionForcesQuadraticTheorem`
→ `ContractionQuadraticToSignatureBridgeTheorem`
→ `QuadraticToCliffordBridgeTheorem`
→ `ContractionSignatureToSpinDiracBridgeTheorem`
→ `CliffordToEvenWaveLiftBridgeTheorem`
→ `PhysicsClosureFull`.

Execution checklist source:
`Docs/PhysicsClosureImplementationChecklist.md`

All canonical chain steps have now executed and Lemma A/B elimination is lodged inside `CausalForcesLorentz31`; the current focus is the post-checklist closure runway, which can now be worked in parallel across bounded file slices.

## C2 Balaban RG Frontier (active 2026-07-25)
Roadmap source:
`Docs/roadmaps/ClayYMProofRoadmap.md`

Concrete module anchors:

- `DASHI/Physics/YangMills/CompactLieBlockAverage.agda`
- `DASHI/Physics/Closure/YMSmallFieldSurvivalAuthority.agda`
- `DASHI/Physics/Closure/YMLargeFieldTemporalCutSeparation.agda`
- `DASHI/Physics/YangMills/BalabanRGLane.agda`
- `DASHI/Physics/Closure/YMBalabanPhysicalBetaBridgeTargetReceipt.agda`
- `DASHI/Physics/Closure/YMBalabanRGScaleTransferFrontierReceipt.agda`

Implementation order:

1. Make the coarse-block interface explicit around `CompactLieBlockAverage`.
   The next concrete artifact is an owned `Q`-adapter surface, not a duplicated
   block-average proof fragment.
2. Thread small-field cutoffs through `YMSmallFieldSurvivalAuthority`.
   Keep the admissible-radius and blocked-oscillation story there.
3. Keep large-field tail separation and transfer-cut control in
   `YMLargeFieldTemporalCutSeparation` and the large-field suppression lane.
4. Use `BalabanRGLane` as the one-step RG aggregator that threads block map,
   small/large split, polymer expansion, and remainder decay.
5. Keep `YMBalabanPhysicalBetaBridgeTargetReceipt` and
   `YMBalabanRGScaleTransferFrontierReceipt` as non-promoting target/obstacle
   records.

## Milestones
1. Canonical spine declaration and import policy. (done)
2. Quadratic route consolidation to the split/parallelogram route. (done)
3. Signature route consolidation to theorem-primary causal classification. (done)
4. Canonical quadratic-to-Clifford bridge from normalized quadratic output. (done)
5. Canonical `WaveLift⇒Even` factorization theorem and bridge threading. (done)
6. Keep closure label registry and status docs synchronized as modules evolve. (done)
7. Strengthen Lemma A/B internals while preserving canonical interfaces. (done)
8. Parallel signature/causal consumer hardening. (active)
9. Parallel dynamics-status + witness threading. (active)
10. Parallel concrete constraint/algebraic-closure wiring. (active)
11. Parallel known-limits consumer uplift. (active)
12. C2 Balaban RG interface wiring. (active)

## Milestone Tasks
1. Keep canonical route map aligned to current implementation:
   `ProjectionDefect → ProjectionDefectSplitForcesParallelogram
   → ProjectionDefectToParallelogram → QuadraticForm
   → ContractionForcesQuadraticStrong → CausalForcesLorentz31
   → ContractionQuadraticToSignatureBridgeTheorem
   → QuadraticToCliffordBridgeTheorem
   → CliffordToEvenWaveLiftBridgeTheorem`.
2. Classify parallel modules as `alternative` or `validation`:
   - `QuadraticFromNorm`
   - `QuadraticFromProjection`
   - `QuadraticFromParallelogram`
   - `QuadraticEmergence`
   - `QuadraticFormEmergence`
3. Ensure closure planning references
   `ContractionForcesQuadraticStrong` for canonical contraction-to-quadratic
   tracking and seam management.
4. Update `PhysicsClosureValidationSummary` plan notes to consume canonical
   spine exports first, then optional cross-check packages.
5. Keep runtime guardrail:
   skip routine direct checks of `PhysicsClosureValidationSummary.agda`
   until runtime bound improves from the current ~1.25h observation.
6. Keep routine guardrail:
   skip routine direct checks of `PhysicsClosureValidationSummary.agda`
   while runtime remains around the current ~1.25h bound.
7. Maintain canonical-first references in repo-facing docs and closure plan
   notes as modules are added/promoted.
8. Re-run targeted checks for canonical bridge modules when updating bridge docs:
   `CliffordEvenLiftBridge`, `CliffordToEvenWaveLiftBridgeTheorem`,
   `CanonicalContractionToCliffordBridgeTheorem`,
   `KnownLimitsQFTBridgeTheorem`.
9. For the C2 lane, keep the work split at the module boundary:
   `CompactLieBlockAverage` for the coarse-map interface,
   `YMSmallFieldSurvivalAuthority` for admissible small-field control,
   `YMLargeFieldTemporalCutSeparation` for the large-field boundary, and
   `BalabanRGLane` for the one-step RG aggregator.
10. Do not collapse the bridge-target receipts into proof owners.  Treat
    `YMBalabanPhysicalBetaBridgeTargetReceipt` and
    `YMBalabanRGScaleTransferFrontierReceipt` as boundary records only.
11. Next bounded validation slice:
    `CompactLieBlockAverage` → `YMSmallFieldSurvivalAuthority` →
    `BalabanRGLane`, then the target/obstacle receipts.

## Exit Checkpoint
- One canonical spine documented and used for closure claims.
- No parallel emergence route required by the closure claim path.
- Open seams listed once, on canonical modules only.
- C2 lane anchored to concrete YM modules with a single coarse-map / cutoff /
  RG-iteration story.

## Assumptions
- Existing projection-defect and energy-split theorem surfaces are stable.
- Alternate derivation modules will remain available as non-canonical checks.
- No theorem statement changes are needed to adopt canonical routing.

## Open Questions
- Should `ParallelogramToInnerProduct` or `InnerProductFromParallelogram`
  be the single exported polarization entrypoint?
- Should canonical exports reference `DASHI.Energy.EnergySplitProof` or
  `DASHI.Geometry.EnergySplitProof` as the stable split surface?
- Which currently exported theorem bundles still import
  `QuadraticFormEmergence` transitively and need rerouting first?

## NS Experimental Sidecar (2026-07-17, non-canonical)

- **Protocol freeze — durable coercivity panel:** no new profile search or
  production launch proceeds until the saved baseline plus radial `-0.04`,
  phase `+0.04`, and coherence `+0.04` can all pass one shared artifact
  contract: validated JSON, stdout, stderr, status, and SHA-256 visible in the
  workspace. The primary event is fixed in advance as the first post-peak
  adjacent positive-input/viscous-loss window with ratio `<= 1`; the new
  factor report compares forcing, packet geometry, and nonlinear alignment
  before treating radial or angular coordinates as explanatory. Existing
  traces remain finite discovery receipts, not causal or theorem evidence.
  **Panel result:** all four traces passed this contract and exhibit delayed
  collapse, but the 50-point trace cadence makes the three preregistered
  factor-decline events simultaneous at first resolution. The next bounded
  milestone is a narrow peak-to-downcrossing telemetry refinement, not a
  fifth shape or another endpoint run.
  **Focused refinement:** the four receipts now show alignment loses roughly
  22--23% from focused-window start to peak, compared with 10--10.5% for the
  forcing and geometry factors. The active discovery question is whether this
  alignment loss can be linked to a concrete triadic phase observable; do not
  infer causality from these finite correlations alone.

- **Current bounded milestone — frozen coercivity transition:** run exactly
  the saved positive-chi survivor (and, only if needed, its strongest radial
  perturbation) with fine frozen-packet checkpoints. Measure
  `Gamma=[N_frozen]_+/(2 nu D_frozen)`, windowed positive-input/viscous-loss
  ratios, packet peak time, and quotient-shape coordinates. This is intended
  to discover a reproducible loss trigger, not to fit a theorem or launch a
  new profile-search tranche. Coarse interaction sampling remains endpoint
  telemetry and cannot support a fine turnover conclusion.

- **Branch-Closing Result (Finite Sparse-Network Retired)**: The 1024-output replay completed with 100% modal activity capture and classified the target shell as effectively dense (`M90 = 742,606`, `M90 / N_nonzero ~ 0.549`, Shannon fraction `~0.57`, IPR fraction `~0.36`, and `C(2048) = 0.0247` with near-total turnover). This retires the sparse finite-network mechanism for the tested critical packet. Future work will not perform phase tuning, pure-helicity completion, mixed-polarization, or search for hand-designed networks.
- **Scaling Audit Closed**: The `(N32,j2,mass=1) -> (N64,j3,mass=8)` map has exact finite static factors `packet=8`, `nonlinear rate=32`, `viscous rate=32`, and invariant replenishment ratio.  Literal dyadic copies are scaling-conjugate diagnostics, so an N128 copy cannot discover a new theorem.
- **Next High-Alpha Experiment**:
  - Work on the quotient by translation, dyadic scaling, and amplitude.
  - Generate non-self-similar profile deformations at fixed nonlinear-to-viscous strength: angular concentration, shell-width, helicity mixture, and spatial localization. **In progress:** `scripts/ns_normalized_profile_quotient_audit.py` constructs the static shape axes, fixes finite critical mass exactly, and makes chi matching an explicit rejection-slice condition rather than a hidden rescaling.
  - For each profile, evaluate the coarse pushforward interaction measure $\pi_\#\mu_t$ using shell offsets, input angle, helicity sector, and locality ratio; use stratified estimation with uncertainty when exact enumeration is too large. **Started:** the profile audit has a finite-stratum shell-offset/angle/locality/helicity estimator plus an exact small-carrier validation surface and finite-Galerkin endpoint turnover telemetry. A bounded chi-matched production census remains pending.
  - Search for a profile-uniform parabolic-window alternative: recurrence, coarse support broadening/turnover, or strict dissipative loss. **Current result:** one positive-signed-chi finite survivor has resolved frozen-packet growth over `.05T`, but its five exact-state segments decay by `.25T` to moving/frozen common-reference ratios `.10985340/.11234973`. A state-anchored local-residence manifest now defines 42 deterministic phase/coherence/angular/radial/helicity perturbations, each renormalised to finite critical mass and required to remain positive-signed-chi and target-dominant before evolution. The current gate is its static admissibility screen, then `.05T -> .10T -> .25T` promotion. Turnover is theorem-facing only on a common high-coverage output carrier or with an omitted-output bound.
  - Only after that alternative survives adversarial profile variation should it become a theorem-facing rigidity conjecture.
- No result from this sidecar is a closure-spine dependency or a Navier--Stokes promotion condition. It may only motivate a later theorem surface after a stable, adversarially tested inequality has been identified.

## Next Skill
`autonomous-orchestrator` to manage the post-checklist closure runway in
parallel, then integrate the landed worker slices back into the canonical
export/control surfaces.

## Active Signature Classification Focus (2026-03-11)

- Keep `ContractionQuadraticToSignatureBridgeTheorem` interface unchanged.
- Replace profile-only internals with a theorem-primary
  quadratic+causal+symmetry classification route:
  `ContractionForcesQuadraticStrong.uniqueUpToScaleWitness`
  -> normalized `Q̂core`
  -> causal elimination/classification
  -> `(3,1)` signature theorem.
- Split the new signature classification internals into two explicit lemmas:
  1) Euclidean/degenerate competitor elimination from cone+arrow compatibility.
  2) Spatial isotropy + one arrow direction + finite speed force `(3,1)`.
- Keep orbit-profile data as a secondary witness/cross-check path, not the
  core theorem driver.

## Closure Pipeline Governance

- `0.1` Governance baseline: done.
  `Docs/ClosurePipeline.md` is now the authoritative Stage C claim map with
  `canonical` / `supporting` / `experimental` labels.
- `0.2` Enforcement pass: done.
  Existing closure-relevant modules are now labeled in
  `Docs/ClosurePipeline.md` and repo-facing citation order is explicitly
  canonical-first.
- Next:
  keep the label registry synchronized with new module additions/promotions.
