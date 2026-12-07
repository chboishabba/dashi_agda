# SeaMeInIt morphology hyperfabric — phases and deliverables

**Controlling product specification:** [Three-result product contract](https://github.com/chboishabba/SeaMeInIt/blob/6ba96e3ce21d76dbed1d365d492f6bd5b2838507/docs/roadmap/three_result_product_contract.md). It reconciles the original design archives with the three independent results. The phase ledger below is implementation/evidence status, not a replacement for the product contract.


**Authority:** DASHI mathematical owners -> SMII implementation -> actual geometry and corpus runs. No SLR dependency or factory work. Original goal: inclusive, repairable scan-to-fabrication protective wearable platform; not a new proof or receipt architecture.

## Controlling construction

Instantiate TypedHyperfabricCore with inhabited incidence at capture, body, motion, field and garment roles. At each shared material address p, the local stalk is Sigma(p, Local(role,p)); restriction is projection onto p. GlobalSection compatibility forces all roles to agree, and transports every role-specific witness to the common address. This is a pointwise glue theorem; global atlas coverage, orientations, transition cocycles and physical embedding validity still require their own proofs. Reuse the existing typed pants interface, coarse/fine reopening, ROM kernel formalism and consumer descent owners.

Goblin: observation kernel can erase a design-relevant depth coordinate. The exact finite front/side specimen proves non-descent and its repair by the missing observation. For linearized observation J and consumer Q, write J=U S V^T and decompose the candidate difference into retained V_r and unresolved V_n. If ||J delta||<=epsilon and ||delta||<=R, then
  ||Q delta|| <= ||Q V_r S_r^-1|| epsilon + ||Q V_n|| R.
Also ||Q delta|| <= ||Q|| R. This follows by orthogonal projection and the triangle/operator-norm inequalities; retain the unresolved term even if the reprojection residual vanishes. Camera/pose nuisance columns must be included; for nonlinear inference add a certified remainder on the admitted neighbourhood. This is a source derivation, not a checked real-analysis Agda proof.

Ogre: exact integer example of opposite quarter-turns preserving segment length, while the sum (twice the average) collapses the segment. Keep embedding and demand-field representations distinct. Area-normalized surface covariance invariant under similarity and the local material residual inverse are given in the existing bridge. A finite point readback is not a proof of anatomical registration. Equal vertex counts do not establish ordered material identity.

Flailing: existing ROM tri-gate meet must preserve geometry and contact obligations; the new proof inverts the meet, without letting one high score compensate for failure. Pointwise samples and time trajectories have different temporal obligations. For a reference triangle let R be the two-dimensional reference edge matrix in its orthonormal tangent frame; let P be the 3x2 matrix of posed edges. The local derivative F=P R^-1 satisfies F^T F=R^-T P^T P R^-1. Its two singular values separate rigid rotations (1,1), stretch and rank loss (zero). This is a derivation, not a global self-intersection theorem. Actual joint, contact, task and calibrated regional deformation envelopes remain required.

## Phase/deliverables ledger

| Phase | Proof source | Implementation | Run / terminal deliverable |
|---|---|---|---|
| G1 capture | exact observation non-descent; linearized bound derived | consumer uncertainty on J,Q | execute calibrated same-time views, bounded nonlinear uncertainty for actual anatomical consumers |
| G2 body shape | local surface rank/orientation and final-byte requirement | reject nonintegral serialization, degenerate faces, duplicate and inconsistent oriented incidence; reload final bytes | inspect raw, refined, repair, export checkpoints; local skull evidence and repair attribution; Afflec route audit |
| G3 material identity | pointwise inhabited hyperfabric compatibility and material fibre reopening | material anchors and local residuals in SMII; strict ordered geometry comparator | preserve source atlas at deformation/remesh, cross-face paths and seam sides on real comparable meshes |
| G4 movement | exact gate inversion, embedding vs demand, trajectory distinction | real sampler rank/finite/shape-fixed guards | admitted real corpus, calibrated regional stretch, coupling, contact and dynamics; legitimate extreme pose retained |
| G5 fields | existing three-kernel, consumer descent | block diagnostic sampler maps at field promotion | mass-weighted B0 error budgets, peaks/nonlinear consumers, tensor transport and history |
| G6 representation | exact averaging collapse control, frame/shape invariant | shape metrics and actual bidirectional diagnostic | independently rendered and measured same-frame artifacts; establish first divergent stage |
| G7 return | ordered material-path readback, typed gluing | barycentric candidate acquisition, no assumed inverse | actual A/B native seam solves, material atlas paths, retention and round-trip |
| G8 suit | metric/constitutive, textile/pants gluing, BT369 donors | retain existing SMII solvers | joint garment fit/clearance, P0 distortion and P2 foldover discrimination, accessible pattern package, thermal/rigid modules |
| G9 closure | global section theorem conditional on actual local witnesses | existing receipt chain, no new automatic authority | digital artifact accepted, fabricated suit, measured wear/ROM/thermal and independent safety validation |

Proof source and test source are not proof checking or physical validation. No SLR runtime. Agda compiler not available in this session; no kernel-check claim. Runtime geometry implementation uses existing SMII NumPy stack. Strict ordered-geometry admission currently deliberately refuses nonidentical neutral/reference arrays, including legitimate remeshes or differently posed carriers, until an explicit material correspondence is available; not a claim that those carriers are intrinsically invalid. No invented physical tissue limits, no weakening of existing policy. Humanitarian under-$100 bulk target remains a design target, not achieved cost or specialist PPE certification.


## 2026-12-07 — Differential and pointwise realization tranche

Historical recovery: SeaMeInIt PR #71 (merged) already provides calibrated cameras, the analytical shape Jacobian, synthetic multiview recovery and a conditioning referee. PR #107 owns morphology calibration and A/B, #600/#601 own the reusable intervention kernel and wearable compiler, #1225 owns adaptive/physical closure, and #1576 supplies oriented seam reopening. Existing source in SMII at b1acb2bb calls inference-only SmplxProvider.joints from the Adam reprojection loop. The source defect is confirmed; the user's local RCA reports prior-only replay within 2.4e-7 and unchanged initialized pose. Do not conflate this replay with the original synthetic #71 experiment, or declare the skull-mode cause without the actual model/readback.

### Exact welds written

- SeaMeInItDifferentialTransportExact specializes Intertwiner from ReopenableConsumerInterventionKernelExact: composeResponse, forwardAgreement, stopCannotRealiseResponse, zeroIsNotDisconnected, translationGauge. The exact finite connected/absent sum type distinguishes a zero observation response from severed reverse transport. This is not an Agda real differentiation library.
- Parent-frame readback and straight-limb outward/travel sign discrimination. For known proper parent rotation P, rest outgoing bone d0 and observed world direction d, a local swing R must satisfy P R d0 = d after normalization; d0 -> P^T d is determined only up to twist. A single bone direction cannot determine twist. Use actual rest skeleton, camera axes and declared hinge constraints, not a guessed universal axis. A neutral reference pose is not proof of admissibility of the observed pose.
- Connected shape/nuisance aliasing: shape+nuisance has a collision (1,0)/(0,1); the calibrated pair reopens shape by subtraction. For real linearization delta y = J_beta delta beta + J_eta delta eta, profiling free nuisance gives J_perp=(I-U_eta U_eta^T) J_beta. Singular vectors of J_perp expose shape directions not distinguishable from nuisance motion. Numerical SVD truncation is an unresolved residual, not a proof. For a bounded nuisance remainder, add its operator norm times the admitted nuisance radius to observation uncertainty before using the previous consumer bound. A nonlinear remainder needs a valid neighbourhood derivative bound.
- SeaMeInItPointwiseReductionExact on this branch proves finite weighted numerator readback, material-map composition and a peak/interpolation obstruction. Use the existing AdaptiveWearableCompilerExact and TypedEvidenceDependencyExact, not a duplicate provenance architecture. The actual pointwise material map is a typed local chart address, not global nearest-vertex identity.

### Controlling route and proof obligations

At each persistent site p, retain capture contribution, local deformation, admitted movement terms and constitutive response in the existing material hyperfabric. A differentiable route T_n ... T_1 must carry the matching action on tangent and cotangent spaces: J=J_n ... J_1, J* = J_1* ... J_n*. Under an exact linear scalar pullback B, the weighted mean commutes with B, not generally peak or variance. For nonlinear/discrete panel and textile decisions, retain the actual feasible alternatives and recompute the consumer objective under interventions; a local additive score decomposition is not causality of the globally selected design.

1. G1: functional provider response and source gradient probes implemented in SMII, plus local nuisance profiling and per-vertex shape-mode readback. Real nonlinear capture/axis convention and calibrated skull/shape confidence unpaid.
2. G2/G4: zero reference geometry separated from per-view pose; parent-relative initialization and joint/contact acceptance require loaded skeleton and controlled observations. Explicitly compare zero-beta template, initial beta, regularizer-only beta, fitted beta, individual signed modes, pre/post repair. Correct derivative is necessary not sufficient.
3. G3/G6/G7: material atlas must be constructed at actual deformation/remesh and selected chart operations; arbitrary nearest anchor is diagnostic. Use historical A/B actual artifacts and measure ordered seam paths. New material-address UV readback retains source incidence only for original faces; inserted regions require a new typed interface.
4. G5: weighted reductions and actual objective terms retained, but the real sensitivity-only sampler cannot produce calibrated pressure/shear/thermal/support simply by renaming its scalar. Three-kernel physical realization and consumer-specific residual/error bounds remain. Peak and variance are sample-wise nonlinear; don't interpolate maxima as though they were per-pose fields.
5. G8/G9: whole constrained physical garment and manufacturing solve. Existing textile/Jacquard, BT369, curvature and physical/adaptive owners retained. Need sewable boundary order, allowance geometry, exact join pairing, valid material transition, material calibration, thermal/mechanical CAD and independent fabrication/wear evidence.

All new proof source is unchecked in this environment. Six differential cases executed in PyTorch CPU using exact committed helper/test blobs; four nuisance profile cases executed using the identical extracted function and test blob. Neither numerical fixtures nor source proofs authorize actual body, garment, or PPE. Runtime and detailed local evidence in SeaMeInIt PR #77 and its linked roadmap. No SLR dependency, no CI requested, no historical artifacts overwritten.

## 2026-12-07 — controlling product contract: three distinct results

Owner clarification: capture is a means to avoid manual measurements, not the
garment design engine. The three independently inspectable results are:

1. **Personal baseline body:** a geometrically faithful individual reference
   mesh, with units, material/anatomical coordinates, and uncertainty. SMPL-X
   is a bootstrap provider, not an imposed body shape or garment template.
   Reject reconstruction artifacts, not unusual genuine physiology. The
   owner's current goblin rejection on main remains controlling; a receipt
   or a corrected derivative does not supersede it.
2. **Personalized ROM/material demand:** apply the admitted, reusable ROM
   corpus/operator to that individual's baseline, keeping body identity
   fixed. Personalize joint ranges, anatomical topology, soft tissue,
   assistive-device interfaces and contact conditions where supported.
   Retain sample/task measures, local deformation, slip, friction, pressure,
   shear, support, clearance, heat and their uncertainty on the material
   manifold. The result is a point/field-wise design-demand object, not an
   averaged body mesh, seam template or final garment. Keep actual material
   response distinct from kinematic demand; evaluate fabric/weave/support
   choices against this demand. Reopen weighted contributions and peak
   cases, including the upstream source and operator identity.
3. **Algorithmically derived garment:** solve seam topology, panel geometry,
   fabric/weave/knit regime, grain, shaping, fit/standoff, and manufacture
   jointly against the personalized demand and functional requirements.
   No prescribed panel count, anatomical panel layout, seam location or
   panel shape. An anatomy mask or historical layout can be a diagnostic
   competitor, not a universal topology restriction. Preserve mandatory
   functional openings and user-specified constraints; safety exclusion
   regions derive from the individual's admitted fields and declared policy,
   not an assumed average anatomy. Optional symmetry must not override
   asymmetric physiology or accessibility.

The original CONTEXT.md sections 0–1 and docs/rom_definition.md already
separate the ROM derivation object from the body and field projection.
docs/pattern_flattening.md describes the legacy measurement-loop route.
scripts/solve_seams.py currently defaults to eight anchors: this is a
search seed/cardinality heuristic, not the product's required panel count.
Audit candidate generation, not just scoring: unrestricted variable
cardinality within a declared manufacturing/search budget, add/remove/move
seams, merge/split charts, darts/gussets/knit changes, and repeat the actual
field/flattening evaluation on each materialized alternative. No universal
named-zone exclusion or hard symmetry assumption unless justified by the
individual's requirements. Existing BT369, PDA/MDL, operator-tree and
material-hyperfabric owners remain the construction basis.

For a candidate seam set S, cut the *face adjacency* along S; valid chart
components and their topology determine the number of panels. Sewability
requires valid nonoverlapping planar charts, matched oriented seam
interfaces, feasible allowance/feature sizes, grain and process constraints.
The seam's physical footprint, not merely its graph centerline, must avoid
prohibited pressure/chafe/slip regions across the declared admissible ROM
and task/load profile. Distortion is a physical/material-relative residual:
a flat chart is not accepted merely because it has a low UV score if its
assembled deformation causes prohibited pressure, friction or shear.
Hard safety and manufacturing constraints are not compensated by a lower
weighted objective. Minimize remaining distortion and risk with material,
seam length, panel complexity and waste as declared objectives; count is a
derived outcome, not a target. If no feasible design is found within the
declared search, report the unresolved obstruction, do not silently relax
risk gates. No assertion of global optimality over an incomplete search.

Coarse-solve the entire garment domain before local chart refinement.
Use the same baseline/ROM identity across iterations; re-evaluate material
response and interface loading after cuts or shaping change. The three
results have independent acceptance: continue solver/physics work using
explicitly admitted controlled carriers even while actual personal capture
is withheld. End-to-end personal manufacture requires all three. The
pointwise explanation travels from finished chart through material
realization and physical objective to the weighted movements; globally
coupled choices require replayed alternatives, not invented additive
causality.

This clarification changes the acceptance target, not the user's original
product. It does not itself change or execute the solvers or close the
outstanding body, real ROM, physical fabric and manufacturing gates.

## 2026-12-07 whole-garment weld

`DASHI.Geometry.SeaMeInItWholeGarmentWeldExact` composes local typed contact, cut-corner source invariance, 369 refinement reopening, Jacquard crossing-word preservation, actual feasibility and finite plan minimization. Existing anti-starburst, dependent pipeline and garment promotion witnesses strengthened. The original sphere benchmark's mixed assumed/measured scores no longer claim a measured winner. The [SMII synchronized phase and deliverables ledger](https://github.com/chboishabba/SeaMeInIt/blob/8e541aaf5e2facb5e538350504534fbab261dffa/docs/roadmap/whole_garment_weld_20261207.md) records exact remaining global geometry, coupled material/ROM and physical obligations; eight exact-source triadic tests and three isolated cut controls executed. Agda source not kernel-checked here. No SLR dependency or production promotion.


## 2026-12-07 — Owner correction: independent hyperfabrics and spatial textile controls

The body and personalised ROM/demand are independently structured hyperfabric
objects, not merely vertices of a garment hyperfabric. The local contact
section in WholeGarmentWeldExact is retained as a port-level construction.
Earlier shared-address morphology sections apply only where the same source
identity is intended (capture/body/material transport), never as a permanent
body-cloth identity.

- TypedHyperfabricCompositionExact (0f984d12) constructs a disjoint union of
  independent typed hyperfabrics plus new typed interface edges. It assembles
  actual component sections with port-agreement proofs and recovers both
  component sections and port values, with pointwise vertex/edge round-trip
  and port conflict obstruction. Binary composition is iteratable. No
  vacuous interface proves a physical connection; actual applications must
  construct nonempty incidences and the appropriate compatibility values.
- JacquardSpatialControlExact (8a5fac06) extends the existing indexed physical
  Jacquard realization with per-pick weft material, loom warp pitch and pick
  advance, feed tension and distinct relaxed pitch/tension. Thread density
  has inverse-length units and a producer-supplied reciprocal law. Identical
  lift programs cannot determine pitch. The compiled rows remain bound to the
  same physical program, not merely equal crossing counts.
- User archive UV unwrapping explanation p34 and glove seam optimisation
  papers p6 expressly target Nike Flyknit-like seam-minimal zoned support.
  Flyknit is knit, not woven Jacquard. Nike FlyWeb is a printed TPU structure,
  a separate realization with locally adjusted structure/density. References:
  https://www.nike.com/flyknit/ and
  https://about.nike.com/en/magazine/nike-new-performance-material-flyweb .
  Woven process prior art: Effect of Weft Yarn Type and Weaving Parameters on
  Surface Roughness and Drapeability of Woven Fabric (2024),
  DOI 10.1080/15440478.2024.2334410. Commercial claims are not calibration.

### Controlling next exact welds

1. G1–G3: instantiate the independent body hyperfabric on actual material
   addresses, tissue/geometry witnesses and uncertainty; retain capture as
   observation, not definition of the body. Preserve source identity in
   transport, including legitimate remesh.
2. G4–G5: instantiate the independent ROM hyperfabric on body-site × pose
   and, separately, histories; demand has target and achieved observables
   distinct. Reuse three-kernel projection and consumer descent. Body/ROM
   ports carry material address and derivative, ROM/demand ports carry
   actual pose/history and uncertainty. Do not conflate independent pose
   samples with a trajectory.
3. G8: material/design hyperfabric includes yarn topology, densities, loom
   controls, relaxed metric, anisotropic effective response and physical
   contact. Use finite indexed ports with actual compatibility witnesses,
   not arbitrary tags. Weave, knit, braid, printed lattice and cut/sew
   are distinct process realizations of the same typed demand contract.
   Establish machine feasibility (reed, take-up, tension coupling, floats,
   yarn continuity, positivity and tolerance) and calibrated constitutive
   response. Optimize variable structure before inserting avoidable seams;
   allow seams where topology, opening, repair, or safety requires them.
4. G8–G9: solve global contact and equilibrium across actual material and
   body histories, with coarse interface state retaining nonlinear
   consumer residuals. Validate achieved support, pressure, slip, thermal
   transport, fatigue and manufacturing against independent specimens.

These are new proof sources, not kernel-checked or physically validated.
No actual body/ROM/material composition instance or loom program was
executed by this tranche. No SLR dependency or CI was requested.
