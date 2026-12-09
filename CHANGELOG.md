# Changelog

## 2026-12-06 — actual Blaze control-flow and mutable-local replay

- Captured actual pinned Blaze frontend bodies for identity, literal, branch,
  and recurrent-loop fixtures on the host-native Rust route.
- Accepted the actual branch and cyclic CFG projections through typed CFG,
  native FRACTRAN execution, graph checkpoint reopening, and positive
  microclock checks. Receipt: `blaze-control-integration-20261206`.
- Accepted a separate compiler-generated mutable-local/register-style addition
  fixture for four input pairs. Receipt: `blaze-memory-integration-20261206`.
- Preserved six refused Blaze bodies as adapter-expansion evidence; fixed-
  address memory, calls/returns, self-execution, self-hosting, and Agda kernel
  acceptance remain open.

## 2026-12-06 — observed Blaze indexed-array body adapter

- Captured the real one-slot `u8` array body, including bounds checks,
  indexed loads/stores, and checked addition.
- Added a fail-closed raw-body adapter and independently replayed it through
  the typed CFG and native FRACTRAN runner for four inputs.
- Promoted the exact adapter result into a `cfg` manifest record while keeping
  the original body/type bytes and refusal frame; the native receipt is
  `blaze-memory-array-promoted-20261206-full/receipt.json`.
- General array promotion, borrow/lifetime handling, calls/returns, and kernel
  acceptance remain open.

## 2026-12-06 — typed-CFG capture transport

- Added a distinct validated `cfg` projection tag to the Blaze capture
  transport, preserving typed CFG JSON separately from legacy DAG graphs.
- Added malformed-CFG refusal coverage while retaining existing graph and
  explicit-refusal behavior.
- This does not claim that the Rust Blaze hook emits CFG projections yet.

## 2026-09-11 — Yang–Mills Path-13 elaboration profiling and RingSolver analysis

- Completed directional energy contraction profiling (`ym-path13-directional`)
  for `BalabanPath13DirectionalEnergyContractionExact.agda` with Exit 0 in
  261.8s, max residency 5.72 GB (down from OOM >32 GB), 425 metas, and max open
  constraints 2. Replaced 12 distinct-axis reflection solvers with the structural
  lemma `scaleSumSubtractCommutes` and `OpaqueAlgebra.scaleSubFactor`.
- Documented the two long-running Poincare-13 elaboration profiling jobs in
  `docs/ym_path13_elaboration_residency_records.md`:
  * Job 1 (2026-09-09 21:47 to 2026-09-10 10:45): ran for 12h 58m 20s before
    terminating on `path13LDLDecompositionRaw = ℚRing.solve-∀` in
    `BalabanPath13GeneratedLDLCertificate.agda`.
  * Job 2 (2026-09-10 11:30 to present): actively running at 20h 20m elapsed
    (20h 05m CPU time, 98.7% CPU, 1.71 GB RSS), having cleared all upstream
    averaging and martingale modules and currently progressing through the
    same 12-variable rational polynomial reflection step.
- Established that memory exhaustion (OOM) is completely eliminated across the
  entire upstream pipeline (held under 1.7 GB RSS), leaving single-core Horner
  polynomial reflection on 12 variables with large rational denominators as the
  sole CPU bottleneck.

## 2026-09-10 — NS literal outer signed-cross decomposition

- Added R590's deep-FL/complement decomposition on R545's literal spectator
  forcing half. Preserves its single resolvent factor and fixed spectator,
  avoiding an unsupported identification with R440's two weighted aggregates.
  Integrated the draft into R569; no analytic payment or Agda check claimed.

- Constructed the conditional R589→R588 producer and its common-cross bound.
  The exact scalar identity is now derived internally from literal masses;
  physical inequalities, quantity identification, and uniformity remain inputs.

- Extended R589 with actual dyadic deep/shoulder masks, complementary finite
  fold recombination, and the exact signed critical-cone decomposition. HH
  uses the minimum input shell conservatively. Physical estimates on these
  masks and Agda elaboration remain outstanding.

- Continued the fetched NS R588 checkpoint `6cd63dcd7` on the isolated branch
  `agent/ns-bidi-r588-continuation`.
- Added R589's literal R440 outer signed-cross decomposition using R581 finite
  routing and R291 additivity, retaining the full amplitude in each class.
  Integrated the draft into the focused R569 frontier.
- Static dependency and whitespace checks pass. No Agda was run. Physical
  uniform payments, R588's full weld, and Clay remain open.

## 2026-10-30 — Alexander G2/G4: periodic open-cap and Nielsen 3-cocycle hard cut

- Directly reinspected current canonical Agda boundary and handle-slide
  owner modules, source Python, external S3 source and conditional HornedC3
  Lean consumer. Also read the latest Agda PRs #1440/#1438 and Lean
  #103, #1414's real B3 full-twist source, the existing S3
  multiplication table, Ibrahim Monster 3B sources and the
  canonical snowball attribution module.
- Extended \`AlexanderHornedTernaryPantsMeridianBoundaryExact.agda\`
  *in place*: exact \`threefoldBasingCocycleIsInverseParent\`
  checks \`phi²(q)phi(q)q=w^-1\`; \`basedPhiFixesParent\`
  and \`basedPhiCubeOnA/B/C\` compute the central \`Inn(w)\`
  third iterate, with \`basedPhiCubeNotIdentityOnA\`.
- Updated the existing \`AlexanderHornedTetralemmaRelativeHandleSlideGateExact.agda\`
  status distinction and nonidentity consumer. No point-set
  handlebody homeomorphism is fabricated.
- Extended original
  \`scripts/alexander_horned_order_three_peripheral_nielsen.py\`
  with generator-wise and \`k=-7..7\` peripheral-conjugator
  finite checks. An independent Python model was executed PASS;
  the committed exact Python file was not executed locally.
- Added \`Docs/topology/AlexanderHornedPeriodicCapCocycleMaxCut20261030.md\`
  and updated the original G1–G6 proof cut, ABC orbit,
  source audit, original inquiry roadmap and planning roadmap.
  Classical free-group cyclic centralizers give the all-integer
  residual \`w^(3k-1)\` no-go; Newman 1931 separately
  forbids nontrivial periodic handlebody actions with a
  relatively open boundary cap pointwise fixed.
- G2 now explicitly requests supported **nonperiodic** relative
  Nielsen slides. G3 actual embedded torus, G4 based
  actual complement inclusion, G5 nested wild stage and
  G6 same-object exterior \`pi1\` remain **open**.
  The original external root-sector C3 action, ABC six-word
  S3 family, polynomial B3 full twist and Monster 3B
  representations are distinct mathematical objects.
- Evidence boundaries: direct GitHub readback and independent
  executed free-word algebra; no Agda or Lean kernel,
  no in-repo preflight, no CI, no protected ESD edits.
  Attribution to Alexander/Hatcher, Newman, Nielsen,
  Artin/Birman, original Ibrahim/Monster3B and DASHI owners
  is retained without proof-authority promotion.



## 2026-10-30 — S3-equivariant three-class middle-child index

- Added 36-case \`middleChildClassCriterion\` to the existing canonical
  ternary boundary Agda module: two ABC relabellings have the same
  unoriented peripheral conjugacy class precisely when they have
  the same middle-generator image \`p(b)\`.
- Reused the pre-existing S3 composition theorem to prove
  \`middleChildIndexEquivariant\` and six orientation-flip facts.
- Independently checked 36 index/class comparisons and 36
  transport cases. Exact-head Agda kernel/CI still unrun.
  The three-class chart is algebraic, not the wild complement.



## 2026-10-30 — ABC orbit follow-on: six genus-one algebraic charts

- Added \`sixPuncturedTorusBoundary\` to the existing Agda ABC
  orbit module, transporting the source-owned Nielsen
  punctured-torus commutator coordinates across all six
  existing S3 permutations.
- Independently executed 6 genus-one, 6 inversion and 36
  group-transport finite cases. GitHub source readback passed;
  the committed Python regression itself, exact-head Agda/Lean
  kernels and CI were not run. G3 embedded-surface geometry
  remains open.



## 2026-10-30 — Alexander horned ABC six-permutation peripheral orbit (PR #1244)

- Reused \`TernaryEndomorphismConjugacyExact\`,
  \`TernaryPermutationS3LawsExact\` and the original meridian source.
  Existing SSSP six linear orders and the external-sector S3 were
  source-inspected, not duplicated or confused with child relabelling.
- Extended the canonical
  \`AlexanderHornedTernaryPantsMeridianBoundaryExact.agda\` owner
  with \`ABCSixPermutationPeripheralOrbit\`: all six anchored
  free-word computations, six distinct oriented normal forms,
  three unoriented conjugacy pairs, and 36 finite S3
  algebraic boundary-family transport cases.
- Extended the existing
  \`scripts/alexander_horned_signed_meridian_stabilizer.py\`
  rather than adding a competing enumerator.
- Documented strict G4 alternatives:
  one selected meridian/stabilizer/based path versus an actually
  geometric orbit-indexed six-boundary construction. G2–G6 open;
  no exact-head Agda/Lean kernel, no CI, no completed embedded
  wild exterior or physical/Monster same-object claim.
- Read the current #1414/#1438 Agda and #103 Lean contexts;
  their theorem ownership remains independent. No ESD edits.


This changelog is append-only. Older mentions of `false` are historical wave
records unless the entry explicitly states it is describing the current live
monitor surface.

## 2026-07-19 — Wetsuit seam optimisation boundary

- Added `DASHI.Geometry.WetsuitSeamOptimisationBoundary`, a fail-closed typed
  carrier for body-zone design priors, material/panel budgets,
  manufacturability evidence, weighted seam cost, admissibility, relative
  optimality, validation gates, and split advice.
- Added `DASHI.Geometry.WetsuitSeamOptimisationRegression` with canonical
  underarm/inner-leg preference and shoulder/spine avoidance prior receipts,
  while keeping continuum optimality and manufacturing authority explicitly
  unpromoted.
- Added the compact aggregate `DASHI.Geometry.WetsuitSeamOptimisation`.
- The module formalises the optimisation and obligation surface only; it does
  not claim universal biomechanics, continuum-mechanics closure, or certified
  manufacture. `DASHI.Everything` was not run in this connector-backed pass.

## 2026-07-13 — P06 duplicate-free valid-walk enumeration

- Added and focused-checked `P06GeneratedWalkUniqueness.agda`.  Under the
  canonical neighbour adapter it proves extension-block `NoDuplicates`,
  recursive block disjointness, and
  `generatedWalkVertexListsNoDuplicates` without postulates or proof-heavy
  `WalkObject` equality.
- Added `GeneratedWalkVertexListSemantics`, packaging generated valid-walk
  lists, extensional completeness, duplicate-freedom, and the single
  `countWalks ≡ length` bridge.
- Added focused-checked additive `P06ConcreteEnumerationEndpoint.agda` and
  `P06SkeletonEnumerationSurface.agda`.  The former makes DFS membership an
  explicit field of a membership-indexed map; neither module touches the
  legacy total-index API.
- Added focused-checked `P06ConcreteSkeletonWitness.agda`, which proves all
  individual-candidate chooseN facts and packages the remaining skeleton list
  obligations (`complete`, vertex-list uniqueness, and count agreement)
  without pretending they are derivable from an arbitrary list.
- Added focused-checked `P06DFSValidWalkSurface.agda`.  It packages the
  minimal per-skeleton `WalkObject` plus equality to `dfsWalkRange`, derives
  generated-list membership and soundness, and adapts map witnesses to the
  membership-indexed endpoint.  It deliberately does not infer path validity
  from `DFSCover` coverage alone.
- `Everything.agda` was not run.  The remaining P06 mathematical blocker is
  now the genuine DFS-valid-walk membership witness; the legacy total-index
  record remains compatibility-only.

## 2026-07-13 — Corrected P06 walk status

- Corrected the P06 record: recursive walk completeness has landed through
  `walkObjectsCompleteByVertices`, and successor-membership inversion has
  landed through `walkObjectsSucMemberByVertices` and
  `walkObjectExtendMemberByVertices` in
  `DASHI/Physics/YangMills/GraphCombinatorics.agda`.

## 2026-10-30 — Pickover real-phase versus graph orbit-sum collision

- Added a stronger exact Machin-rational regression to `scripts/check_pickover_exact_interval_certificate.py`: the entire (99^k\bmod 9999) chart is identical (=297) for (k=120,720), yet actual `sin(99^k)` signs are rigorously opposite. Prior mod-101 witness and exact sign source owners reused.
- Crosswalked PR #1438 graph C3 orbit-sum and `Physics.WaveAlgorithmLift`: compatible, symmetrized graph structure is not a real signed circle-phase certificate. The terminal `k=9999!` sign remains open; existing naive pi-interval width obstruction remains method-specific. No ESD modification, no CI, Golden kernel pending.

## 2026-10-30 — Analytical j-invariant Bishop trigonometric phase to actual Pickover consumer

- Added `PickoverAnalyticJHistoricalPhaseConsumerExact.agda`, reusing original `JInvariantBishopTrigUnitPhaseExact`, `JInvariantBishopQFromUnitPhaseExact`, analytical j-fibre and non-descent owners rather than a new abstract phase ontology.
- Source-written exact equality `Im(bishopTrigPhase dataSet theta)=bishopSin dataSet theta`, consumer recovery from a retained three-time analytic phase and a separately required true-angle terminal producer certificate. No false identification of modular q/j finite values or their phase with the actual terminal sine. All three golden TOE roots import new owner; kernel pending, no ESD edit or CI.

## 2026-10-31 — rigorous large-precision Pickover sign controls

- Added `scripts/check_pickover_large_exponent_complex_phase_certificate.py`, independent dynamically scaled fixed-point complex powering with rigorous seed/rounding/product-error bounds. Locally executed equivalent implementation: signs (-,-,+,+,-,+) for k=(1,2,6,24,120,720), 1465 decimal precision and 7088 multiplications for the largest control. The 9999! terminal phase remains open and requires a source-specific compressed certified real-phase witness, not only a finite cyclic orbit. Original Bishop/Machin/Pickover authorship and attribution preserved. No ESD edits or CI.
