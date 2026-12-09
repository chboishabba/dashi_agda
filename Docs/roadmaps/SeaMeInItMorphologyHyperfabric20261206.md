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


## 2026-12-07 — Reconciled P0 terminal plan: actual three independent results

Authority: JMD / DASHI mathematical constructions and SeaMeInIt product
contract; external prior art remains attributed. This updates the existing
G1–G9 ledger, not a new architecture. Preserve G6 representation/A-B and
G7 return/cut obligations as well as the newer coarse-fine chart work.
PR #1578 is the proof branch; SeaMeInIt #77 is the product branch.
Reopened both heads and the base/master owners. PR #1291 was inspected for
changed-file donors, but the returned list is capped at 3000 and does not
establish exhaustive absence of a lemma elsewhere in that branch. PR #1560
is a computation/history donor, not a physical shell solver.
PR #690 owns proof-carrying Jacquard motifs; #838 dimensional textile
mechanics; #842 stitch operational semantics, equilibrium, slip, bending,
calibration and fracture. Do not recreate these owners.

### Written this tranche

- SeaMeInItDomainHyperfabricExact (4c9937ae, 6300533a) instantiates
  TypedHyperfabricCompositionExact through inhabited site and site/history
  ports. Component internal hyperedges survive; assemble and project the
  three independent sections; actual reference/kinematic payload agreement
  at every index. Contact is a relation over distinct body/cloth identities
  with a history and evidence, not a shared permanent address. Actual
  anatomical edge and history incidence, physical payloads and global
  contact solving remain producer obligations.
- SeaMeInItBoundaryConditionedSearchExact (b0ef6aff) supplies the exact
  conditional minimum over a declared nonempty finite family of feasible
  boundary states, with two independent local candidate families at each
  boundary. Local minima lower the same-interface costs; selecting the
  least conditioned cost gives a global bound over the declared family.
  Reverse specimen: left costs (0,4), right (5,0); independent minima
  cannot be joined, true admissible minimum is 4. This is NOT proof of
  decomposition of a general contact/shell objective. For a nonseparable
  term retain its state in the separator or explicitly evaluate it.
- Existing validation root SeaMeInItGovernance imports both new modules,
  named composition and spatial Jacquard controls (14ed2f1d).
- Product #77: spatial weave patch uses positive nonuniform cell widths and
  pick lengths, actual chart coordinate centres, feed/relaxed forces
  independently retained; does not claim arbitrary machine-local pitch.
  Joint finite comparison enumerates complete cut × material × rest-chart
  designs under the same admitted motions and hard response gate. The
  actual winning evaluation is consumed without rerunning callbacks.
- Existing orthotropic Green-strain energy now yields reference membrane
  resultant S=dW/dE and world-frame current resultant F S F^T/J, J =
  sqrt(det(F^T F)), both N/m. For W=1/2(kw e11^2+kf e22^2+
  2c e11 e22+ks gamma^2), gamma=2e12, symmetric contraction gives
  S11=kw e11+c e22, S22=kf e22+c e11, S12=ks gamma. An objective
  minimizing strain energy alone rewards soft materials; support/response
  is a separate constraint. This is a source derivation and numerical
  model, not a kernel-checked real derivative or pressure prediction.

### Terminal deliverables and decisive remaining welds

| Gate | Reuse / written | Exact remaining proof + product work | Acceptance artifact |
|---|---|---|---|
| G1 capture | PR71 cameras/Jacobian, differential response and nuisance profiling | prove/measure nonlinear consumer bound incl. camera/pose nuisance and local uncertainty; source acquisition for actual carrier | source-bound independent view/scan comparison, crown/skull checkpoints, no unauthorized fit promotion |
| G2 baseline | actual final-byte rank/incidence validation, parent-relative rig and reference representation | geometric registration with scale/orientation and tissue uncertainty; constrain only supported anatomy, fix actual goblin root cause | accepted baseline mesh, real comparison, subcarrier coverage and explicit uncertainties |
| G3 atlas | material fibre, ordered corner rechart, typed domain ports | actual source-face barycentric transport across remesh and inserted domains; coverage and overlap transition cocycles, tangent/normal orientation; sufficient residual bound per consumer | personal address atlas with roundtrip and source-to-target correspondence evidence |
| G4 ROM | PDA/coupled ROM grammar, sample-vs-history and gate inversion | actual anatomical/rig/contact/task constraints, time/history where needed, continuous enclosure or measured sample scope | admitted personal L0/L1/L2 corpus and consumer-relative L3 convergence, not averaged embedding |
| G5 demand | three kernels, pointwise reduction, new independent domain composition, dimensional textile donors | actual reference/kinematic port payloads; W-weighted projection Gram and residual, peak/tensor/history transport; target vs achieved support/thermal fields, calibrated contact response | reusable queryable body/ROM/demand operator and per-history source/readback, physical quantities only in domain of calibration |
| G6 coarse geometry / representation | sphere BT369, exact nine-child pruning, previous A/B material transfer and rechart owners | bind actual global chart cover and orientation; vector/multichannel residual bounds, common refinement and separator states; real same-frame A/B readback, compare measured projection and map distortion | whole-carrier coarse solve with reopenable fine coordinates and bounded consumer loss, no starburst or unsupported inverse |
| G7 topology and return | cut-corner materialization, finite oracle, ordered source paths, conditioned search theorem | generate actual whole-domain candidates via 369/PDA, preserve oriented seams and corners, complete cut-family scope and conservative history footprint; reverse selected paths and compare actual A/B | selected whole topology, valid chart cover and seams, no preset panel count, compare feasible competitors |
| G8 material/rest geometry | membrane energy and resultant, joint design enumeration, spatial weave bind, stitch/finite equilibrium/slip/failure | connect coupon-calibrated nonlinear anisotropic law, contact balance and heat; impose support vs pressure bounds, interface traction/heat continuity, relaxation/crimp and machine feasibility; geometric shaping, ordered seam chains and allowance/notch constraints | real edit-ready 3D assembly and candidate cut/knit/weave files; P0 distortion and P2 foldover discrimination; common objective and hard gates |
| G9 manufacturing | existing pattern model and original adaptive-suit modules | calibrated fixture and fabricated comparisons, closure/donning, pressure/friction, ROM, thermal, fatigue, module safety, cost and repair | SVG/DXF/PDF + CAD/manufacturing instructions, BOM and physical validation before deployment |

Critical path for the personalized terminal: G1/G2 -> G3/G4 -> G5 ->
G6/G7/G8 -> G9. Parallel path: use independently admitted analytic
or measured controlled carriers to develop G3–G8 without pretending to
repair the personal capture. Do not hold all design work hostage to a
licensed asset. G9 cannot be promoted on synthetic controls. Do not weaken
the owner's main-branch rejection; actual Afflec baseline, licensed model
and full integration remain unpaid.

### High-alpha prior-art calibration

- Nico Pietroni, Corentin Dumery, Raphael Falque, Mark Liu, Teresa
  Vidal-Calleja, Olga Sorkine-Hornung, Computational Pattern Making from
  3D Garment Models (2022), DOI 10.1145/3528223.3530145: anisotropic
  flattening, darts and seam matching baseline.
- Katja Wolff et al., Designing Personalized Garments with Body Movement
  (2023), DOI 10.1111/CGF.14728: movement-aware shape, then fabrication.
- Andebet Kassaw and Million Ayele, Effect of Weft Yarn Type and Weaving
  Parameters on Surface Roughness and Drapeability of Woven Fabric
  (2024), DOI 10.1080/15440478.2024.2334410: interacting weave controls.
- Krishma Singal, Michael S. Dimitriyev, Sarah E. Gonzalez, A. Patrick
  Cachine, Sam Quinn, Elisabetta A. Matsumoto, Programming mechanics in
  knitted materials, stitch by stitch (2024), DOI 10.1038/s41467-024-46498-z:
  stitch topology and yarn are distinct controls, variable rigidity and
  seamless interfaces; reuse as coupon model donor, no universal law.
- Nikoletta Christidi, Christian Louter, Mariana Popescu, Designing
  tailored knitted textiles using nonlinear Force Density Method (2026,
  12 January), DOI 10.1007/s44223-025-00111-5: constrained form finding,
  empirical architecture/force-density mapping and fabricated graded
  textile. Load- and boundary-specific scalar force density is not a
  general wearable stiffness tensor. Reuse inverse/forward comparator,
  not the numerical thresholds of an architectural membrane.

Local execution: exact spatial_weave.py Git blob b86550f8 (four isolated
controls passed). Extracted MembraneLaw + metric_response source from
joint_metric.py blob 7918ddc4 matched 4535 chars, FNV32 d35e719c: four
isolated controls passed (resultant, derivative, objectivity, contrast).
At extension 1.2, current resultants 0.0264 and 1.056 N/m for synthetic
soft/stiff laws. Derivative 0.5279999999441287 vs 0.528 J per unit stretch.
These are not an integration run or human support threshold. Agda kernel,
full suite, real body/ROM and fabrication were not run. No SLR/CI. No
claim of full P0 closure.


## 2026-12-07 — P0 conjugated atlas, physical balance, conditioned refinement

Continue the three independent product results and G1–G9, not a new
architecture. The owner supplied Theodosiadis and the E8 directional
lattice work as cross-pollination. External prior art: Eleftherios
Theodosiadis, *Explicit Multi-slit Loewner Flows and Their Geometry*,
Computational Methods and Function Theory (2024),
DOI 10.1007/s40315-024-00567-y; arXiv:2210.11396.
JMD / DASHI owns the following atlas/consumer/369 synthesis. No claim
that Loewner conformal maps are garment isometries, that E8 acts on
anatomy, or that this proves the analytic Loewner PDE or the E8 adic
programme. The attachment is the existing SMII P0 roadmap.

### P0.1 — actual overlap geometry

SeaMeInItAtlasConjugacyExact (3c52ed38, 6bf20236) proves identity,
inverse, triple-overlap cocycle, composition of intrinsic evolution
through reversible charts, and exact consumer reopening using the
original CoarseFineRelativeFibreExact. On a common material overlap
carrier M, T_ij=h_j h_i^-1, U_i=h_i U h_i^-1, hence
T_jk T_ij=T_ik and T_ij U_i=U_j T_ij. The actual signed material
reversal is instantiated using the original material-fibre involution.
PR #1579's directional lattice imports GovernedIndexedResidualCubeExact;
the SAME master owner now receives all six actual atlas/evolution faces,
giving equality of opposite routes. No E8 branch merge required.
Governance aggregate includes this source (86ce4bff).

SMII material_atlas.py binds ordered source triangles to reference
geometry and incidence hash, not merely equal face labels. For an
affine transition A, v'=Av, p'=A^-T p, G'=A^-T G A^-1; these give exact
in-model pairing and metric evaluation, with orientation sign det(A).
The selected cut route constructs a source-face-total atlas and rejects
duplicate ownership. Actual overlap maps across distinct remeshes,
transition cocycles on a common refined subdivision, inserted material,
anatomical registration and finite numerical error certification remain.

### P0.2 — consumer enclosure

SeaMeInItPointwiseReductionExact (d19ba696) extends ORIGINAL ROM sum
and max with monotonicity and two-sided enclosure on nonnegative Nat
codes, and weighted numerator enclosure. SMII obtains measured finite
projection errors e=|f-Bc| from the actual source samples. At a
barycentric query, e_q<=sum b_i e_i; for an absolute edge-difference
consumer, e_edge<=e_i+e_j. For normalized nonnegative task weights w,
mean error<=sum w e, peak lies between max(v-e) and max(v+e) over ALL
admitted samples, including zero-weight samples. Weighted centering is
an orthogonal projection in weighted L2, hence
|std(actual)-std(v)|<=sqrt(sum w e^2), giving a variance interval by
squaring the nonnegative endpoints. The variance/signed-real derivation
is not a kernel-checked proof. Floating point is not certified directed
rounding; actual source residuals, basis Gram, full history, uncertainty
calibration, tensor transport and continuous enclosure remain.

### P0.3 — physical balance

Reuse existing membrane law and textile equilibrium/slip owners.
For UV deformation F, grain rotation R, Fg=FR, E=(Fg^T Fg-I)/2,
S=dW/dE, derivative in original UV coordinates P=Fg S R^T.
For a linear triangle area A0 and shape gradients grad Ni, internal
corner force f_i=-A0 P grad Ni. Since sum grad Ni=0, internal forces
cancel; objectivity gives torque cancellation. Assembling by actual
node incidence gives the finite free-DOF residual. Fixed-coordinate
reactions are distinct from free residuals. SMII now solves finite
anchored dead-load equilibrium with admissible backtracked descent,
retaining selected geometry and residual, rather than merely evaluating
a supplied pose. This is a diagnostic membrane solver, not calibrated
shell bending/contact/complementarity/thermal/friction, not a global
existence or minimum proof. Full discrete contact, seams and body
reaction coupling remain.

### P0.4/5 — inverse process and whole-domain optimization

Existing conditioned minimum and nine-cell triadic owner reused. For
every cell v and retained separator state s, compute the minimum over
its declared feasible coarse terminal options and splits with all nine
child states: C_v(s)=min_o [cost(o)+sum C_child(s_child(o))].
Uninhabited states are infeasible. Cross-child interaction must be
retained in the state or explicitly charged in the option. This solves
the finite declared family and returns actual payload, not a relaxed
independent local optimum or universal convergence. Actual production
separator compiler from coupled traction, geometric continuity, heat
and process constraints is the remaining payment.

SMII whole-design route evaluates manufacturing feasibility and explicit
objective-scaled process cost on each actual cut/material/rest candidate
BEFORE selection, not after local minimization. Finite weave policy checks
chart-bound patch, relaxed width, end/pick capacity, crossing-run and
supplied warp/weft feed force bounds, refuses unknown feed forces.
This is not a universal loom or calibrated material response compiler.
Reed/take-up, selvage, inter-patch continuity, curved variable density,
knit/print realization and calibration still need actual machine evidence.

### Acceptance and remaining terminal route

| P0 | This tranche | Decisive remaining payment |
|---|---|---|
| 1 | reversible overlap/cube source; reference-bound affine atlas and ordered cut coverage | global common-refinement atlas across distinct carriers and real acquisition; actual A/B material return |
| 2 | finite measured residual + consumer intervals; written Nat enclosure | actual ROM/B0 data, tensor/peak history bounds, nonlinear continuous and numerical certification |
| 3 | actual finite nonlinear anchored membrane solve | assembled seam/contact complementarity, bending/slip and thermal, calibrated physical law |
| 4 | whole-candidate process feasibility/cost and finite weave envelope | calibrated inverse response and machine-specific compilation, actual textile prototypes |
| 5 | exact nonary interface-state dynamic program | actual geometry-derived separator/options, bounds for unresolved fine couplings and real whole-body solve |

G1/G2 personal capture and goblin refusal, G4 actual admitted personal
ROM, G7 ordered seam chains/allowance and G9 physical validation remain
controlling. Do not infer P0 closure from finite controls. Parallel
controlled geometry route remains valid, not a substitute for personal
baseline. No SLR dependency or CI. Eight isolated pytest regressions
passed against exact atlas/solver/test blobs and fingerprint-matched
extracted metric/ROM/triadic functions (see SMII roadmap). Anchored
fixture load .528 N, equilibrium x=1.2000000216193083 m, residual
7.177610505948451e-8 N after 37 accepted descent steps. Agda not installed;
new proofs not kernel-checked; full integration/physical runs unpaid.


## 2026-12-07 — P0 physical separator compiler and sewn thermo-mechanical solve

JMD / DASHI owns the new integration; classical domain decomposition,
Schur elimination, linear-triangle FEM and unilateral contact are prior
art. Reopened #1291 (e637a9a2) and its canonical
TypedHyperfabricPantsGluingBridgeExact owner on master/SMII branch;
#1579 (46da476f) remains the directional/cube donor and is not modified.
Reopened original BlockSchurStructure and BlockSchurCoercivity. Do not
infer a positive uniform coercivity gap for arbitrary membrane states
from a structural Schur identity. The pants seam certificate does not
rewrite incidence; actual explicit oriented seam pairs do that here.

### Proof bodies and exact finite compiler

SeaMeInItSeparatorGlueExact (c01d429d, f9f0e030) defines shared-node
trace compatibility, derives agreement and obstruction, and reopens
a global nodal state from covered incidence plus proof-independent
local values. Same-trace dominance proves that a cheaper local state
with identical separator cannot change admissible outside continuations
or increase their additive cost. This is the actual pruning rule, not
a general claim of shell energy factorization. Schur definition is
derived from the existing BlockSchurStructure. Integrated into
SeaMeInItGovernance (2099c470). Agda unavailable, source not checked.

The SMII producer assigns each complete face factor once using the
centroid in supplied partition coordinates, and computes the separator
as nodes(region faces) intersect nodes(all other faces). Nodal option
state is (world x,y,z,temperature), exact index identity; per-face
material rest UV is retained separately. Child combinations are joined
by indexed common-node states; dominated same-trace realizations may
be discarded, compatible alternatives retained under explicit budget.
The existing nonary DP returns the selected payload, and reverse
reopening checks global nodal coverage and equality. Costs are exact
Fraction sums of evaluated nonnegative floating-point face costs,
not directed-rounding certification or continuous global optimality.
Initial naive Cartesian expansion failed the budget; early prefix
compatibility and then shared-incidence indexing repaired this.

### Actual physical producers

For each triangle with current edge matrix D, G=D^T D, barycentric
reference gradients rows B=(-1,-1),(1,0),(0,1), current area A,
and sheet conductance k in W/K, the linear thermal operator is
K_f=k A B G^-1 B^T. Assemble actual nodes. Eliminate free interior I
with retained free separator b:
S=K_bb-K_bI K_II^-1 K_Ib, r_b'=r_b-K_bI K_II^-1 r_I.
Reopen T_I=K_II^-1(r_I-K_Ib T_b); verify original free heat balance.
Each connected thermal component must reach a Dirichlet anchor.
Dense finite reference, no transient convection/radiation or sweat.

Explicit seam pairs validate the actual oriented face edges and chart
boundary incidence. Union only those endpoint pairs; never identify
distinct cloth nodes just by equal source vertex id. Retain per-face
rest UV and chart-to-assembly maps. Ideal no-slip, zero thermal
resistance weld, not stitch compliance, friction or pressure law.

Existing membrane solver now receives sewn nodes and per-face rest
geometry. Optional unilateral Cartesian lower bounds yield reaction
lambda=max(0,-net) at active free bounds and zero elsewhere;
projected descent retains feasibility, using actual displacement in
Armijo comparison. Distinguish fixed-DOF reaction demand from contact
reaction. This is a discrete axis-aligned nodal obstacle model, not
general body-surface contact. The staggered coupled solve evaluates
temperature-dependent face material laws and current-geometry thermal
conductance, and rechecks both residuals on the SAME final state.
Bounded nonconvergence is not promoted. This does not prove stability,
physical calibration, or arbitrary coupled existence.

### Executed local evidence and next welds

SMII #77 isolated pytest 15/15 (7 new and 8 prior), exact new
separator_design.py / membrane_equilibrium.py / test_separator_design.py
blobs and retained fingerprint-matched dependency slices.
Nine-node, eight-face mesh: 81 exhaustive complete states; depths
0,1,2 all recover the exact same evaluated minimum 2.0. Indexed
join trials 81,850,2417 respectively (not directly comparable to
full assignments); prefix-only join had 9922 and 11561 at depths 1,2.
No claim of generic speedup vs exhaustive enumeration.
Thermal interior nodes 1,7 eliminated; retained node 4; 2 W heat
source, max free residual 5.684e-14 W, matches monolithic solution.
Two-panel fixture: six cut nodes remain six without explicit seam;
oriented seam yields four assembled nodes. Continuous lower-bound
contact reaction .231 N, zero penetration, bounded free residual.
Coupled 0.1 N fixture with temperature-dependent synthetic law:
two outer iterations, x=1.02775834 m, T=310.41827501 K at node 2,
final force residual 8.573211232598688e-8 N and heat residual
5.684341886080802e-14 W. Zero mechanical budget refuses convergence.
No full package, actual body/ROM, calibrated or hardware run.

| P0 | Paid this tranche | Remaining decisive work |
|---|---|---|
| 1 | explicit sewn/cut incidence and global shared-node reopening | actual cross-remesh material common refinement, full anatomical atlas and A/B transfer |
| 2 | separator identity and exact finite same-trace dominance | actual ROM/B0 error payload, continuous directional bounds, coarse/fine residual certification |
| 3 | membrane + Cartesian contact + steady thermal + same-state coupled solve | general body contact/friction, bending, seam compliance, transient thermal and calibrated physical response |
| 4 | inherited process envelope; ideal sewn reference supports material/thermal inverse | calibrated process/constitutive library, accessible machine compilation and physical specimen |
| 5 | actual nonary mesh-factor compiler and indexed compatible joins | scalable candidate generation, sparse separator elimination, whole-body chart/ROM/process integration and continuous lower bounds |

Retain G1–G9 and three independent terminal results. Next production
weld is source-bound actual ROM/demand histories feeding the physical
candidate solve, and actual selected assembly feeding process/allowance
constraints, with hard guards at every admitted history. Existing
partition_from_design_candidates is not yet automatically running the
new coupled solver. Neither a finite search nor a converged synthetic
fixture authorizes human fit or fabrication. No CI, SLR dependency,
E8 edits, merge or physical acceptance.


## 2026-12-07 — original ROM -> sewn physical candidate -> manufacturing selection

This tranche connects the existing three-result path rather than adds
a new carrier. Reopened #1291 e637a9a2 and existing SMII #1578/#77.
JMD/DASHI owns the consumer/geometry integration; classical FEM,
thermal conduction, domain decomposition and broad-phase distance
bounds retain prior-art ownership. No new analytical claim for Loewner,
E8, anatomical symmetry, or continuous garment optimization.

### Actual source roster and proof

SeaMeInItPointwiseReductionExact (2b8361f2) extends the ORIGINAL
ordered contributions with AllHistories admission, zeroWeightDoesNotDischarge,
historyReadback along an actual inverse, and a concrete zero-measure
weighted-numerator collision separated by the unweighted peak.
All hard history predicates are required independent of the measure;
w(q)=0 does not inhabit a physical predicate P(q). Source written,
Agda not installed, not kernel-checked.

The original ROM aggregation producer now retains the digest of the
actual numerical basis (canonical shape + float64 ordered values),
reusing the existing pointwise digest rather than inventing a parallel
basis. The physical adapter refuses absent/mismatched basis identity,
incomplete original admitted ordinal/pose roster, mismatched per-field
measures, missing uncompressed demand, or a different declared reference
carrier digest. Duplicate pose names remain distinct ordinals. Explicit
source cloth correspondence, loads, anchors, heat and contact lower
bounds still come from the source history producer; these are NOT
inferred from a ROM coefficient or assumed body-to-cloth identity.
A bijective sewn-to-source nodal map is mandatory for this adapter;
ambiguous split cloth loads refuse a candidate, not the entire search.
Actual assembly and source order are retained and inverse reopened.

### Physical demand consumers and objective

For same-carrier reconstructed field v and measured finite residual
e=|actual-v|, retain both actual values and conservative v+-e enclosure.
For P1 temperature cap T_cap, check solved nodal T <= lower(T_cap)
at every vertex; barycentric interpolation preserves this comparison.
For explicit source-face edge-basis direction a=(a1,a2), current
direction t=normalize(a1(x1-x0)+a2(x2-x0)), compare achieved
t^T N t (N/m) with max upper nodal demand on that face. Constant
face resultants bound the affine nodal floor in this finite model.
This is NOT a pressure or injury threshold.
For a risk face with vertices x_i, centroid c and r=max|x_i-c|,
all face points lie in the ball B(c,r) by convexity. For a seam segment
s and footprint radius rho, distance(c,s)>r+rho implies every point
of the face is farther than rho from s by the triangle inequality.
Reject possible overlap when upper nodal risk exceeds the threshold
and this strict separation cannot be established. Euclidean distance
is a lower bound on intrinsic surface path distance, so the broad
phase is conservative (may reject valid candidates). It checks solved
finite histories, not arbitrary continuous histories, actual allowance
geometry or directed-rounding certification.

The existing evaluate_domain/FullSuitPartitioner receives the assembled
physical evaluator. Per candidate: geometry and paired-seam length
admission; actual source-face ordered constitutive parameters;
design-specific positive sheet conductance; solve EVERY admitted history;
verify convergence and hard demand; compute normalized weighted SOLVED
membrane energy; add seam cost once and declared process cost once.
Manufacturing callback sees actual solved payload before selection;
consumer copies protect the retained result against ordinary mutation.
Prescribed-pose energy is not re-added, and legacy diagnostic path
remains. Process compiler and demand callback must be supplied; this
does not certify machine or real wearable feasibility. Public
partition_from_rom_histories retains source demand/residual fields and
the actual selected assembled histories. The separate nonary
finite-state compiler remains available; it is not automatically
invoked as a production-scale coupled initializer by this new route.

### Executed finite controls

Four focused pytest cases passed against exact committed history_physics
and membrane_equilibrium blobs, matching extracted original thermal/seam
and joint_metric functions, and exact committed reference test blob.
See SMII roadmap for source identifiers. Two-history, two-triangle
synthetic specimen: both histories solve; weight-zero hazard rejects
sewn candidate while uncut candidate passes. Source ordering deliberately
permuted and inverse readback verified. Solved energy .001383679861952214 J,
x=1.0278951754533996 m, T=310.4203462241005 K at source node 2,
free residual 9.608940954031198e-8 N, heat residual 0 W. All-clear
sewn control charges seam .28284271247461906 J once, total
.28422639233657127 J. Wrong basis, missing history, different carrier,
ambiguous weld, zero-step convergence refused. Directional and thermal
gates and legacy path exercised. Original actual producer-to-pattern
integration tests written, not executed in complete package. No
personal body, calibrated fabric, hardware, CI or kernel run.

### Remaining P0 terminal cut

| P0 | This tranche | Remaining substantive producer |
|---|---|---|
| 1 | explicit reference/basis/ordered sewn node correspondence and inverse readback | actual cross-remesh common refinement, anatomical acquisition and independent body/cloth atlas |
| 2 | original admitted roster and actual finite source residual consumer enclosure | actual ROM and B0 source payload, continuous history/tensor bounds and numerical certification |
| 3 | physical candidate solves across each admitted history, finite force/thermal/risk consumers | general body contact/friction, bending, seam compliance, calibrated multi-physics and pressure |
| 4 | whole-candidate physical and manufacturing demand path | actual calibration, process compiler and machine/allowance evidence |
| 5 | connected whole-domain finite cut/material candidate search with solved energy replacement | scalable geometry-generated candidates and nonary/Schur continuous refinement integrated with actual ROM |

G1/G2 personalized body acceptance and G4 actual movement producer
remain controlling upstream dependencies, but controlled geometry
advances independently. Next concrete work: source-bound cross-mesh
common refinement and actual load/demand/boundary-condition producer
from the personal body + ROM kernels, with generalized seam/contact
constraints and continuous consumer residual. No implication of
terminal garment or human safety acceptance.


## 2026-12-08 — actual common refinement, moving anchor and native ROM source

Retain G1–G9 and the independent body, ROM/demand and garment results.
Reopened SMII #77, DASHI #1578 and #1291, the original
rom_sample_morphology_and_transfer_contract.md and sampler_real,
material_geometry, basis and aggregation owners. JMD/DASHI owns
the integration; classical P1 Galerkin/common refinement, weighted
SVD least squares and virtual-work adjoints are prior art. No claim
of novelty for those general methods, nor inference of E8 or C3
symmetry in anatomy.

### P0.1: common refinement and work dual

SeaMeInItRemeshWorkExact (cd2ff87e, validation import f933ed2a)
reuses canonicalLeastTypedObservationJoin and proves concrete
three-corner Nat work identity, composition of producer-paid duals,
and a coarse observation non-inverse counterexample. It does not
prove floating mesh predicates or analytic signed-real derivatives.
Agda not installed; source-written, not kernel checked.

SMII common_refinement.py constructs actual intersections of two
positive oriented triangulations on a DECLARED shared chart. Refuse
positive-area overlap, mismatched coverage or exhausted reference
budget. Integrate degree-two products of P1 functions on fan
triangles of overlay polygons. C_ij=int psi_i phi_j, P=M_t^-1 C,
reverse Q=M_s^-1 C^T, load dual P^T=C^T M_t^-T, hence f^T Pv
=(P^T f)^T v. Constants in the target basis imply conservation of
the chart integral. Reverse projection is not an inverse in
general. Measure max absolute field difference at overlay polygon
vertices (affine on each intersection). At each target node retain
the maximum face discrepancy of incident target faces; interpolation
of this envelope bounds discrepancy everywhere in the finite overlay.
This is numerical P1 geometry on the chart measure, not certified
rounding, an anatomical registration, a surface area measure without
the appropriate Jacobian, or universal cross-remesh inverse.

Moving BodyClothMap consumes original reopen_material. For ordered
body triangle edges e=x1-x0, f=x2-x0, c=e cross f, n=c/|c|,
cloth node y=sum w_i x_i+r1 e+r2 f+r3 n. Keep separate cloth
identities and actual anchor residual. Let alpha=(w0-r1-r2,w1+r1,
w2+r2). Then Dy[dx]=sum alpha_i dx_i + r3 (I-nn^T)dc/|c|,
dc=(dx1-dx0) cross f+e cross (dx2-dx0). For cloth force q define
g=r3(I-nn^T)q/|c|, u=f cross g, v=g cross e. Transposed corner
forces are alpha0 q-u-v, alpha1 q+u, alpha2 q+v; accumulate via
actual body incidence. This is the derivative of the declared
moving-anchor embedding, including normal offset, not an assertion
of fixed physical contact or a body/cloth equality.

### P0.2: actual producer, rank-aware basis and finite error

Original KernelProjector.encode remains its historical adjoint.
fit_field solves actual weighted SVD least squares sqrt(W)B, reports
rank, coefficients and signed residual. Original coefficient exporter
now uses this fit and retains uncompressed remapped kinematic proxy
and signed residual. New optional --out-native-history in original
sampler records neutral mesh, original native posed geometry and proxy
for EVERY sampler-admitted original ordinal, including zero measure,
and actual native legality rejections. Native writer/readback refuse
incomplete or unordered roster; atomic archive write. Native archive
aggregator consumes original gate/reduction, explicit demand and
observations producers, same native reference basis; restores original
ordinals after PDA filtering. No kinematic proxy becomes Pa, N/m or K.
The added reader/aggregate path and sampler CLI are source-written,
not full-package or asset executed.

body_history_source.py and public partition_from_body_histories
receive actual original aggregate and separately declared cloth
carrier. Pull back basis and actual per-history demand through
material anchors or optional verified common chart Galerkin transfer.
When overlay supplied, require matching ordered source/target faces
and agreement of anchor chart coordinates with target coordinates.
Retain actual transferred field, original coefficients, source
weights, native identities and measured transfer error. Total
conservative demand bound is |transferred actual - reconstructed|
plus nodal overlay error envelope. Existing history_physics and hard
thermal/line-force/risk consumer receive the combined bound; do not
invent a continuous-time guarantee. Explicit physical boundary
conditions are required on cloth nodes with provenance. Body-to-cloth
geometry is an initializer and dual load receiver, not a source of
calibrated body loads. No source body/cloth identity is assumed.
Nodal-only route remains finite nodal demand, no cross-face bound.

### Evidence and remaining decisive cut

Five isolated regressions passed (0.09 s latest local run) against
exact committed overlay/body anchor/test blobs, fingerprint-matched
latest writer prefix and basis fit with original relevant helper
extracts. Crossed square: four overlay cells, integral 1/3 preserved
to floating tolerance, nonlinear field discrepancy .25 per target
face, reverse projection not inverse. Different node counts: affine
field recovered. Irregular 4-to-5-node control: six overlay cells,
face errors .24511055/.24511055/.23076923/.23076923, nodal envelope
bounds all overlay vertices to 2.78e-17 numerical slack. Moving
anchor centered FD max 6.19e-11, work difference 2.78e-17, net
force translation check at roundoff. Nonorthogonal basis original
adjoint [61,15] vs actual coefficient [2,-1]; rank-one minimum norm
[1,1], residual [-1,0,1] to roundoff. Native zero-weight and
rejected ordinal archive control passed. Full source-to-PDA and
body-to-cloth integration tests written, unexecuted. See SMII ledger
for exact provenance and limits.

| P0 | This tranche | Remaining decisive producer |
|---|---|---|
| 1 | actual common-chart overlay, independent moving anchor, work adjoint | actual global anatomical chart acquisition/registration, partial or inserted material, multi-chart seams and global source geometry evidence |
| 2 | rank-aware projection, native history export/reopening, overlay residual transfer to existing physical consumers | actual admitted personal capture/ROM, calibrated independent demand/observation producers, continuous time and directional tensor transport |
| 3 | correct moving-normal force adjoint and preserved downstream physical history route | general surface contact/friction, bending, compliance and calibrated body reactions |
| 4 | source uncertainty now available before manufacturing selection | actual material/process calibration, machine and allowance compiler |
| 5 | whole-design route now has independent body/cloth input and common-chart error | sparse scalable overlay and separator solve, geometry-derived cut generation, full actual asset integration |

G1/G2 goblin and G4 flailing refusal unchanged. New native archive
is a source artifact, not admission to clinical, personal fit or
manufacturing gates. Native legality and PDA are separate; explicit
demand/observation and boundary providers remain controlling.
No CI, new SLR dependency, merge, real asset, physical or kernel run.

## 2026-12-08 — recover existing textile owners and pay finite geometric contact/topology weld

Audit: #1578 start efbb094d, #1291 e637a9a2, #842 merged, #690 merged, #838 open, SMII #77 start f54a6dd0 and #71 merged. Actual master/#1578 blobs for QuasiStaticTextileLoadTransferExact db37d851, KineticSlipEvolutionExact 13709f61, BendingTorsionTextileLawExact 074f6451 match. Existing TypedHyperfabricCore/pants glue, original WholeGarmentWeldExact, BoundaryConditionedSearchExact, nonary/Schur and RemeshWorkExact retained; rechecked the finite minimum/pruning constructors against actual source. No generic inverse replacement. Classical prior art: Li, Kaufman, Jiang, Codimensional Incremental Potential Contact (2021), arXiv:2012.04457; Grinspun et al., Discrete Shells (2003), DOI 10.2312/SCA03/062-067; Pietroni et al., Computational Pattern Making from 3D Garment Models (2022), DOI 10.1145/3528223.3530145. JMD/DASHI contribution is the material/observer/physical/production weld.

SeaMeInItSweptSeparationExact c1ded56f / 0d3ccb13, governance import 12331043: actual Nat weighted endpoint gap proof using distributivity and exchange, explicit different-axis endpoint collision counterexample, direct reused friction/kinetic/bending dimension witnesses. Source written, not kernel checked. For real triangle support geometry the derivation is: if all n dot (a_i-b_j)>=d then for any barycentric convex weights the pair gap is their convex combination and >=d. If the same n witnesses both ends of a linear segment, each corner-pair gap is affine and >=d throughout. The implemented adaptive witness refuses unresolved intervals; no exact floating predicate theorem. Broad phase enclosing sphere contains all six endpoint corners and hence their convex hull. Different endpoint axes do not suffice. No inference of physical pressure from cage multipliers.

SMII concrete payments (see whole_garment_weld_20261207.md for exact commit/test provenance): whole-triangle support cage, swept mesh broad/narrow phase and actual row/work reaction, oriented hinge energy and analytic nodal derivative, lagged friction capacity and energy, explicit separate-node stitch/thermal seam links, coupled steady solve and original admitted trajectory hard guard. Actual whole-domain weighted dual forest cut family + reverse cut removal with disk materialization and forbidden-edge guard; paired local seam chains; strict variable allowance, notch source-parameter transport, retained layout affine, manufacturing cost before selection. Nine focused tests executed in isolated local namespace; no complete package/Agda/real body/physical acceptance. New compliant-seam and full history integration unexecuted. Existing source-history adapter explicitly refuses ambiguous loads on split seam nodes.

Exact remaining terminal lemmas/welds:
1. G1-G3: actual body capture/registration and partial multi-chart overlap coverage, signed cocycle and real A/B error. Independent material/inserted cloth identities. No anatomy inferred from synthetic geometry.
2. G4-G5: admitted native body histories through existing PDA, explicit real trajectories with interpolation bounds, original three-kernel (K_ROM,K_fab,B0) calibrated physical demand, directional tensor/work transfer. Per-cut-node load/constraint and heat partition must preserve totals and virtual work; physical material and demand calibration not inferable from geometry alone.
3. G6: reuse conditioned minimum/Schur/nonary; compile actual face/hinge/seam/contact factors, every crossing factor charged exactly once at containing ancestor and boundary includes every shared variable. Relaxed minimum is valid lower bound only when it enlarges the feasible set and preserves/lower-bounds cost; actual solved accepted design is upper bound. Existing pruning soundness then applies. Sparse solver, actual candidate production, refinement by measured bound gap; no false universal optimum.
4. G7: existing BT369/mincut/PDA and LSCM/xatlas candidates need actual whole-domain comparison, physical seam footprint (allowance, stitch), source-parameter match and actual chart-to-machine serialization. Strict chain/allowance/layout code now pays finite realization; remaining legacy path migration and grain/material process calibration.
5. G8: production nonlinear contact feature/axis switching on certified swept feasible steps, incident-face self collision, stick/slip/open history, compliant load partition, sparse consistent derivatives and mesh-dependent constitutive calibration, transient heat and actual loom/knit/material inverse. Cage only conservative feasible branch; lagged law only supplied state; compare C-IPC/discrete shell benchmarks. Empirical coefficients and physical certification are distinct obligations.
6. G9: exact winning geometry, physical state and process program to existing SVG/DXF/3D assembly exporter and verify reconstructed output, independent actual fabrication, wear, motion, safety, thermal/fatigue and accessibility/cost. Actual evidence external to formal proof.

Next: local integrated synthetic acceptance and native-source weld, cross-factor coarse/fine compiler; then actual calibrated data/hardware. Keep whole-first, reverse solve and residual refinement. No new receipt architecture, no CI, no merge. Source-written Agda proof bodies require kernel execution; not presented as checked.

## 2026-12-08 — actual finite cross-factor closure

Existing search owner SeaMeInItBoundaryConditionedSearchExact (dda59462) now proves floorLower, restoreFactorLower, finiteRelaxationLower, finiteGapClosed and ownerCostAdditive over frozen factors, actual finite minimum and nonnegative Nat costs. Owner additivity is over concatenation; unique factor ownership and complete incidence remain paid by the actual compiler, not inferred from this lemma. Existing SeaMeInItRemeshWorkExact (737d05c8) adds arbitrary finite splitWorkExact, splitLoadConservation and normalizedSplitLoad over shared integer numerators plus explicit same-average/different-peak example (2,2 versus 1,3). No claim of kernel acceptance or exact-real floating point geometry.

SMII #77 now extends existing nonary min-plus compiler with actual hinge, compliant seam, thermal link, contact cage, friction and signed source factors, LCA ownership, sparse incidence counts, frozen cost tables, valid omitted-factor floors, actual incumbent readback and monotone debt restoration. Independent 81-state exhaustive comparison matches depths 0,1,2; 7 rounds close exact finite gap at 58198800358583005/72057594037927936. Actual coupled solver consumes finite feasible initializer then rechecks physical equations. Surrogate bound is NOT a bound on different outer stored-energy objective. Split load policy W with P^T W=I gives actual force/heat conservation and work-dual readback; hard peak consumer inspects actual split sides. Native archive -> PDA -> common refinement -> coupled history exercised with ordinals 0,3 surviving, 1,2 explicitly refused. Explicit fatigue clock required for native gaps. Isolated local suite 23/23 in 1.52 s, source fingerprint details in SMII roadmap. Agda kernel not available; no full-package/public native-to-pattern or real asset acceptance.

Terminal cut: actual G1–G5 personal capture and calibrated demand/material/trajectory producers; G6 sparse nonlinear solve and continuous refinement with bounds on SAME objective (finite cross-factor compiler paid); G7 real topology/backend and production footprint; G8 general seam-aware contact/slip evolution, transient heat and calibrated process laws; G9 exact export and physical wear/fit/thermal/fatigue/cost acceptance. Continue actual geometry producer/solver and bounded integrated runs, not additional conditional inverse or receipt architecture.

## 2026-12-08 — sparse physical operators and strict outer objective bound

Recovery: existing DASHI.Analysis.BlockSchurStructure and BlockSchurCoercivity checked on #1578 branch. Do not introduce another inverse abstraction. Actual thermal interior elimination uses sparse factorization and matrix-free S v=D v-B^T solve(A,B v). For exact SPD block system, y=A^-1(r_i-Bz), residual interior A y+Bz-r_i=0 and residual boundary B^T y+D z-r_b=S z-(r_b-B^T A^-1 r_i). Positive Schur quadratic follows by applying original positive quadratic to (-A^-1 Bv,v); actual numerical producer rechecks full original residual, not a claimed uniform spectral bound. Sparse membrane H_GN=sum A_f J_f^T C_f J_f is positive semidefinite by constitutive positivity; damping makes its free-DOF restriction positive definite. This is only a descent metric; actual nonlinear energy and unprojected force Armijo are authoritative. No stress-curvature or stability theorem.

WholeGarmentWeldExact d0b9f976 adds outerScore, outerSeamFloor, outerStrictPrune and zeroRemainderTies as exact Nat numerator proofs in original owner. Seam cost plus nonnegative stored/process cost gives lower bound on SAME outer objective; strict inequality retains deterministic equal-score comparison. Unlike the previous surrogate, this is directly used before expensive assembled histories on #77. Formal bodies written, no Agda kernel execution.

SMII concrete commits and numerical evidence in whole_garment_weld_20261207.md: sparse assembly, explicit/matrix-free Schur (largest 1681 nodes, 8241 matrix nnz vs 2,825,761 dense entries, heat residual 6.25e-13 W); sparse constitutive metric (33 vs 8 accepted steps in one unrotated fixture, same force tolerance); strict outer seam floor across cuts/materials, exhaustive comparator; spatially indexed strict planar referee. 28/28 isolated regressions, exact test/source blobs and fingerprints recorded in SMII. No installed-package, actual personal asset, full-body scale, physical or Agda acceptance. No claim of measured total runtime or memory speedup.

Remaining terminal cut: actual G1-G5 capture/registration/ROM and calibrated independent physical producers; G6 sparse thermal and membrane metric paid, stronger same-objective bounds, sparse contact/seam/shell operators and continuous refinement; G7 real topology/back-end and process/footprint constraints; G8 seam-aware moving contact, transient heat, stick/slip/open evolution, calibration; G9 actual verified serialization and wear/fabrication/cost. Next pay trust-region contact with complete swept recheck and declared seam incidence, actual public native-to-pattern and export integration, then local asset run. No CI, merge, new SLR dependency or full-system promotion.

## 2026-12-08 — trust-region surface separation and selected fabrication realization

Existing SeaMeInItSweptSeparationExact (29c36498) adds actual Nat numerator proofs boxSquaredRadius (sum of three coordinate squares bounded by 3*r^2), cancelTrustPrefix (induction), trustGap (additive radius-budget cancellation). Real geometric derivation: each linearly moving point in a triangle is a convex combination of moving corners, hence norm displacement <= sqrt(3)*rho for coordinate box radius rho. Triangle inequality gives centre distance <= initial enclosing radii + both displacement bounds + actual point separation. Subtract the budget to obtain clearance. Retained-axis support inequalities give segment clearance via existing sweptGap; independent whole-sweep checks before reselecting separating axis. Winding locally constant on connected cloth component avoiding closed body surface, so original exterior witness at one representative/component after whole-face separation suffices in exact geometry. Actual numerical predicates are not exact-certified; no body self-intersection/injectivity proof. No generic inverse replacement, no claim C-IPC equivalent. Existing textile friction/hinge owners unchanged.

SMII #77 concrete moving sparse contact branch, actual sewn adjacency (not mechanical node quotient), bounded Dykstra halfspace projection/NNLS-like sparse reaction solve, actual energy and same-state force/thermal gates. Finite initializer restricted to trust box and swept-verified. Retained axes can reopen as geometry moves. Incident/seam-adjacent faces remain outside positive-clearance model; local fold/self-contact and complete stick/slip/open evolution unpaid. Same adjacency used in declared trajectory segments. 1/1000 narrow pairs fixture, three scalar nonzeros, 6 N balanced reactions, axis switching around obstacle with tunnelling refusal. Original dense comparator retained.

Manufacturing: actual per-face grain axes mapped by retained proper chart rotation to one declared sheet warp modulo pi; all-face admission before selection, no grain guess. Strict selected SVG/DXF/3D assembly export consumes exact retained charts, contours, marks, source pairs and affine, canonical mm and inverse SVG y map, actual separate node and per-history readback. Synthetic 9->12 assembly nodes, both ordinals 0/3 including zero measure, 10 vectors and paired notches, 300x247 mm sheet, verified actual files. 34/34 isolated regressions, exact source hashes and excerpts in SMII roadmap. No full installed-package, actual source asset, public native-to-pattern entry, real machine or Agda execution.

Terminal cut: G1-G5 real personal capture, anatomical/partial atlas, native trajectories and calibrated independent physical producers; G6 full-body benchmarks, sparse consistent shell/contact tangents and continuous same-objective bounds; G7 real BT369/back-end and footprint/process comparison; G8 incident/seam fold contact, evolving friction and transient thermal, calibration; G9 actual full native-to-selected export execution and physical acceptance. Next focus installed-package and actual source-asset runner, then calibrated material/geometry producer and complete nonincident + incident collision. No new receipt architecture, no CI, merge, SLR dependency or full-system promotion.

## 2026-12-08 — original public native-to-production and sparse common-refinement acceptance

Reopened existing SeaMeInItRemeshWorkExact (228ff3ac): commonAddress/addressRefinement, WorkDual/composeWork, exact split-work and load conservation. No new theorem owner needed for sparse storage. Original Galerkin P=Mt^-1 C, P^T=C^T Mt^-T by work pairing; mass positivity is integral of squared P1 field, with every vertex incident to a positive-area covered face. Constant preservation follows from P1 partition of unity and same overlay measure, Mt 1=C 1 and Ms 1=C^T 1. Sparse numerical implementation verifies both row sums, original mass residual and actual positive-area overlay coverage; dense comparator retained. Not exact-real floating predicates or anatomical registration. 625/676-node overlay fixture, 9216 vs 1.44M Cartesian pair visits, affine error 4.44e-15, actual load conservation. Existing exact work owner unchanged.

SMII #77 actual public native-to-pattern-to-selected-export methods executed in isolated source-matched namespace. Two material/two topology candidates, original native+PDA refusals, zero-weight movement retained, independent cloth, sparse overlay/physical/contact, actual verified SVG/DXF/3D assembly. 40 passed, 1 deselected (full BodyCarrier builder/loader test); 10.45s. Five public selection method excerpt fingerprint be86799/18080, exact new source/test blobs in SMII roadmap. Bounded subprocess runner with 90s default, phase checkpoint, kill on timeout and no overwrite. Original authorized-body gate now required on personal scope, original BodyCarrier V2 policy and exact final-export file/ordered native geometry checked. Native SMPL-X neutral can differ from repaired body; legacy nearest-neighbour seam-proxy remap is NOT physical material transport. Real registered trajectory map still required when not same geometry. No real asset available; checkout DNS failed, smplx absent, no installed-package or Agda execution. No new generic inverse.

Terminal cut remains actual G1-G5 authorized body/rig and native-to-final registered trajectory, partial anatomical charts, calibrated demand/material/process producers; G6 actual full-body benchmarks/continuous objective bounds, nonlinear shell/contact tangents; G7 BT369/back-end/footprint and machine inverse; G8 incident folds, evolving friction and transient thermal; G9 installed-package and actual asset/physical validation. Synthetic public native-to-production path paid in isolated namespace, not physical completion. Local run commands committed docs/native_acceptance.md. No CI, merge or new SLR dependency.

## 2026-12-08 — registered native-to-person trajectory and three-object closure

Original RemeshWorkExact, AtlasConjugacyExact, DomainHyperfabricExact recovered. New RemeshWorkExact b550fbb9 normalizedWeightedCap is finite Nat numerator interpolation-cap proof using original split shares/work sums; oppositeDiagonalCentreLoss is a concrete same-nodal-data/different interior interpolation witness. Analytic whole-overlay proof: each common polygon is convex, difference of the two P1 embeddings is affine, norm of any convex combination is bounded by corresponding convex combination of norms. Thus per-overlay-vertex max bounds whole cell, not merely original nodal errors. Same global barycentric stencil on a glued target vertex gives identical P1 scalar readback in exact arithmetic; actual numerical comparison uses 1e-12 coefficient tolerance plus per-movement actual value disagreement guards. Moving normal residual fields still require actual posed overlap checks, cannot infer from scalar stencils. Multi-chart complete face partition and strict disk predicates, actual target stretch and overlay error; no claim automatic registration, partial atlas completeness, global injectivity or continuous nonlinear trajectory. Proof bodies written, Agda not installed.

SMII #77 registered transport and atlas consume actual declared common material charts, original material geometry and sparse overlay, original target basis/demand/PDA and public whole-garment search, actual selected export. Closed tetrahedron 4->5 vertices/4->6 faces, 4 patches, affine readback; opposite diagonals identical vertices but .1m interior error refused; native 3 -> accepted target 4 -> independent cloth 4, retained ordinals 0/3, 1/0 measure, actual bounded worker and verified fabrication output. 44 passed 1 deselected 12.02s, exact blob/fingerprint and residuals in SMII roadmap. Actual personal final file hash and original BodyCarrier V2 authority remain mandatory, new native-only source acquisition avoids claiming target map and binds original body bytes. Real SMPL-X/native-only CLI, full installed-package and BodyCarrier dependency test unexecuted; actual personal asset absent. No CI or promotion.

Big picture: three independent hyperfabric objects (body, personalized ROM/demand, garment realization), same controlling product contract. Synthetic public closure now demonstrated with registered remesh, not real-person product readiness. Real authorized anatomy/rig and material charts, calibrated independent physical sources, actual BT369/full-body comparison and first minimal sewn garment fit/wear/thermal/cost run are critical path; advanced textiles/modules and physical safety, economics and deployment downstream. No further generic inverse architecture; pay actual source, numerical and empirical obligations in existing owners.

## 2026-12-08 — material inverse on original physical operators

SMII #77 fits the original four-parameter Green-strain membrane law using actual coupon force-channel operator at known geometry, full rank and bounded weighted condition, independent holdout and positivity of the conditional coefficient box. Exact linear identity: D=diag(1/error) A, D^+D=I, theta_hat-theta=D^+ eta for |eta_i|<=1, hence coordinate bound sum_j |D^+_{ij}|. Requires exact D and one constant law fitting training observations; not proof of real fabric law or uncertain equilibrium. Thermal scalar k via intersection of |a_i k-y_i|<=error_i for original unit sheet triangle operator; informative independent holdout. Selected history gates, actual coefficients, lot identity, observed strain hull/temperature interval, retained original provenance in exports. No new generic inverse or proof owner; analytic payment recorded, no new Agda source/kernel claim. Prior art Wang/Ramamoorthi/O'Brien, Data-Driven Elastic Models for Cloth: Modeling and Measurement (2011), DOI 10.1145/1964921.1964966, distinct from SMII constant-law inverse.

49 passed, 1 deselected isolated suite; five new calibration controls, synthetic 120/80/30/20 N/m and .3 W/K recovery, independent holdout, negative controls, actual public selection/export; exact numerical and source details in SMII roadmap. Physical measurement protocol committed. No real coupon/body/fabricated garment, installed-package or Agda execution. Critical path actual body/rig, registration and independent physical demand/coupon observations, real solve/competing topology, assembly and measured wear comparison via existing physical closure. Normalized fabric preferences and legacy sphere ICP are not physical material or anatomy authority. No CI or new SLR dependency.

## 2026-12-08 — observed body residual and line-calibrated compliant seam

Actual SMII #77 addressed scan fit uses explicit face/barycentric P1 observations, weighted sparse inverse and regularization restricted to measured interpolation support. Independent held-out capture and geometry bounds; unobserved vertices retain prior. Not individual observability or automatic anatomical correspondence. Ordered same-incidence target reopening reuses original moving-anchor differential; P1 difference affine on shared face so norm bounded by nodal maximum. Existing RemeshWorkExact normalizedWeightedCap/convexity and work-dual owner sufficient. No new generic inverse.

Seam line law k_line L g and h_line L deltaT identified by conditional scalar interval intersections with independent held-out observations; actual paired rest length lumped to endpoint links. Existing RemeshWorkExact.splitLoadConservation already gives sum_i k ell_i=k L when tributary shares sum to L. Uniform jump energy and heat invariant to subdivision. For nonuniform endpoint vector jumps a,b, lumped squared mean (||a||²+||b||²)/2 minus exact affine integral (||a||²+a·b+||b||²)/3 is ||a-b||²/6; do not claim exact consistent integration. Actual stiff seam solver required exact positive stitch tangent (B^T diag(k) B) tensor I_3, since original metric omitted it. Positive semidefinite by sum k||Bv||². Original energy/force gates unchanged. No new proof abstraction or kernel execution.

52 isolated tests passed, 1 deselected, 12.23s; new scan + seam tests .29s after tangent correction. Synthetic 20mm scan displacement, unobserved vertex retained, same-incidence native translation; 1m seam 2/3/5 links gives .1J at .01m uniform gap, .5W/K total conductance, actual two-history compliant solve. Exact source fingerprints and limits recorded in SMII roadmap. No real scans/coupons/physical garment, installed full package, legacy helper or Agda execution. First real specimen now requires actual anatomical addresses, authorization, ROM, demand/boundary data and measured material/seam inputs; no synthetic promotion.

## 2026-12-08 — consistent P1 seam and load/thermal history

Original RemeshWorkExact work and split-load conservation owners reused. Actual SMII #77 paired edge affine jump d(t)=(1-t)a+tb yields integral_0^1 ||d(t)||² dt=(||a||²+a·b+||b||²)/3, by integrating quadratic monomials; two-point Gauss rule pays exact P1 energy and thermal bilinear form. Subdivision additivity by integral on same material edge, signed incidence J yields PSD J^T diag(k ell) J and exact work-conjugate force. No new Agda proof source or kernel acceptance. P1 triangle mass operator A/12*(I+ones) retains original face load virtual work and integral; actual cut-side scattering, separate lumped load conservation. Explicit timed backward Euler storage retains actual predecessor split state, original Schur operator plus positive diagonal C/dt, same-state residual. Discrete sum storage = applied heat + Dirichlet reactions by zero row sum conduction. No continuous temporal convergence, thermophysiology or exact floating proof. Finite initializer explicitly refused for unpaid consistent/storage factors.

57 isolated tests passed, 1 deselected in 13.59s; five new controls, nonuniform seam 2/3/5 pair refinement, distributed work, dense/sparse storage balance, explicit history sequence and public actual rectangular cut/selected export. 6->8 assembly nodes, 0/3 ordinals weights 1/0, .5s each, actual loads .002N/.04W, 12J/K, predecessor tampering refused. Initial triangle-fan cut physically converged but strict allowance union refused, not weakened. Exact source/run details in SMII roadmap. No real capture/coupon/garment, installed package or Agda execution; no new architecture or SLR dependency. Critical path remains actual acquisition/physical inputs and first specimen, remaining collision/friction/environment/allowance and full-body performance obligations.

## 2026-12-09 — shared-feature continuous separation and finite consistent physics

Original SeaMeInItSweptSeparationExact and RemeshWorkExact retained. Analytic shared-feature plane construction: for affine midpoint edge e(t), fixed witness n0, N(t)=e(t) cross (n0 cross e(t)) annihilates e(t), and is quadratic. Signed relative corner gap N(t)·d(t) is cubic for affine d(t). If the quadratic normal has Bernstein coefficients N0,N1,N2 and displacement endpoints d0,d1, gap coefficients are N0·d0, (N0·d1+2N1·d0)/3, (2N1·d1+N2·d0)/3, N2·d1. Bernstein basis nonnegative and sums to 1. Strict positive coefficients on all nonshared corners and nonnegative coefficients on split common corners give separation of the nonshared interiors throughout the interval; coincident common corners annihilated exactly in the mathematical model. Shared vertex case affine fixed normal. Adaptive interval witnesses, explicit bounds, no exact-real numerical predicate or general completeness. Static witnessed normals give actual equal-and-opposite local zero-gap sewn endpoint cage rows, not exact nonlinear contact derivative or full physical reaction law. No new Agda source or kernel acceptance.

SMII #77 actual strict allowance failure reproduced (zero-area difference but false covers), bounded outward expansion 1e-8 mm restored covers of all parts while retaining valid single disk; actual contour and cost/export retained. Original consistent seam Gauss row supports and unary backward-Euler storage included in finite initializer; independent swept and same-state physical residual still controlling, exact finite surrogate not whole continuous physical optimum. Final 62 isolated tests pass, 1 deselected in 17.95s. Actual previously refused loaded fan selected material a, 4->7 independent assembly nodes, both histories 0/3, consistent seam, transient storage, incident guard and finite initializer together, force 8.11e-8 N, heat 1.14e-13 W. Initial guard-only solve exceeded 20s; actual sewn endpoint cage reactions restored bounded solve. Detailed source fingerprints and negative controls in SMII roadmap. No real capture/coupon/garment, installed full package, Agda execution or SLR dependency. Remaining critical path actual acquisition and measured physical inputs, evolving friction/finite-thickness contact and thermal accuracy, actual topology and process comparison and first sewn specimen.

## 2026-12-09 — rate-independent tangential history on actual material contact

Recovered master DASHI.Physics.Textile.KineticSlipEvolutionExact (OpenStax scalar kinetic threshold/force and one Newton step); it is not the new quasistatic return map, and no generic inverse owner needed. Actual SMII #77 model minimizes .5*k||d-z||²+c||z|| over plastic increment z for fixed d=q-p, c=mu*N>=0,k>0. For fixed radius of z, Cauchy-Schwarz gives collinearity with d at optimum (or d=0 gives z=0). Scalar minimization gives ||z||=max(0,||d||-c/k). Thus elastic e is radial projection onto cap/k disk; k||e||<=c; plastic dissipation c||z||>=0, equality in the elastic region. Reduced potential .5*k*r² below yield and c*r-.5*c²/k above; gradient continuous, PSD Hessian kI or (c/r)(I-u u^T). Exact model-level derivation, no Agda source/kernel claim. Existing original work/trace owners used for actual split-node state; co-rotating frame not full convected geometry. Prior art Laursen/Simo 1993 DOI 10.1002/nme.1620362005, not novelty claim.

SMII actual safeguarded physical solver and finite initializer consume reduced potential, elastic storage separated from plastic dissipation. Explicit ordered fixed body-face histories, prescribed normal checked against actual cage reaction or coupled bounded same-increment reaction fixed point; no trial plastic state commit, active status and same-state residual gate. Unloaded/re-engaged reset convention, unobserved onset/release work not accounted. No general changing-face, deforming contact metric, body tangential wrench transfer, finite thickness, impact, heating or measured physical friction. Final 65 isolated tests pass, 1 deselected, 18.48s. Loaded history actual 1N reactions, stick/slip/unloaded/re-engaged, .002600510649410323J slip dissipation, coupled zero seeds recover same state in 2 iterations loaded, one unloaded, one-iteration refusal; original public uncut 0/3 history and verified manufacturing exports, tamper refusal. Exact hashes and source limits in SMII roadmap. No full package/real body/coupon/garment, Agda acceptance, CI or SLR dependency. Remaining critical path real acquisition, material and demand calibration, actual contact features/full-body comparison and first physical garment.

## 2026-12-09 — adjacent contact transport and original BT369 physical comparison

Existing SeaMeInIt atlas/work and moving-anchor geometry reused. Actual SMII #77 adjacent loaded contact transport uses oriented shared unit edge u and old/new current normals n,m: R=[u,m×u,m][u,n×u,n]^T. Both bases orthonormal and positively oriented; R^T R=I and R u=u, inverse is transpose. Translate about shared edge, reopen retained old local plastic position and express in new tangent frame. Current unfolded face segment crosses declared shared edge, actual source incidence and endpoint triangle containment checked; no automatic tracking or continuous world-time proof. For frozen local plastic anchor q=A^T(x-o), dq=A^T(dx-do)+(dA)^T(x-o); actual reduced potential gradient g=k elastic, ge=g1 r+g2(r×n), gn=g2(e×r). Original normalized edge and normal adjoints pay body negative gradient, with cloth-body virtual work and net force/moment from rigid invariance. Only frozen-anchor increment, not complete derivative of transported history or total normal contact wrench. Existing work owner retained, no new Agda source or kernel execution.

Original BT369 generator exact blob 7283847ec0892dc32050857a8bdf3d30246660e5 actually executed on synthetic fan with artificial failure field; 18 policies one exact cut, original dual-forest baseline one cut, two materials, same physical and manufacturing objective, hard footprint and carrier refusals. Scores 0.015254876589012357 vs 1.5536814574110835 J-equivalent, uncut baseline wins. No privileged BT promotion, actual Afflec/LSCM/xatlas comparison remains. SMII full isolated 68 tests passed 1 deselected 22.98s, final six focused 2.56s, actual body adjoint/force/moment/tamper checks and loaded adjacent face switch. Exact source and limits recorded SMII roadmap. Remaining actual acquisition/calibration, automatic contact tracking, combined sewn friction and full-body/physical acceptance. No real asset, installed-package, Agda/CI/SLR dependency.

## 2026-12-09 — weak nuisance and vertex displacement bounds

The existing [differential transport owner](../../DASHI/Geometry/SeaMeInItDifferentialTransportExact.agda) now contains an exact finite cancellation family: a shape-unit change can be observationally identical to a compensating nuisance change, even when the nuisance response is weak relative to the retained observation scale. It also proves monotonicity of the additive projected observation budget in natural-number norm units. These sources are not Agda-kernel checked in this environment.

SeaMeInIt PR #77 extends the actual capture profiler: if the weighted observation difference is y = J b + N c + e, projecting away the retained nuisance directions gives ||PJ b|| <= ||y|| + ||PN|| ||c|| + ||e||. Its per-vertex SVD consumer bound retains both resolved and unresolved shape components and takes the minimum with the unconditional parameter-radius bound. Four explicit pairwise radii are required; no defaults are treated as calibration. Six isolated tests passed (200 seeded systems plus deterministic controls); actual licensed-body execution and uniform nonlinear remainder calibration remain open. This is shape-only numerical evidence, not an authorization of the previously rejected body or a real-valued SVD kernel proof. See SeaMeInIt's docs/roadmap/material_fibre_realisation_20261206.md on the existing material-fibre branch.

## 2026-12-09 — finite-domain capture and active observation selection

The existing [differential transport proof owner](../../DASHI/Geometry/SeaMeInItDifferentialTransportExact.agda) now extends the weak-nuisance witness with exact scale/shape cross-term accounting, parent-path envelope induction, pairwise remainder composition, augmentation of a sufficient observer, and an arbitrary finite nonnegative weighted-envelope inequality. Repeat-front and free-pose side observations have concrete depth collisions; the calibrated side observation is sufficient for the finite depth consumer. Source is written, not Agda-kernel checked. Continuous SO(3), real ellipsoid and numerical QR bounds are not established by these finite Nat lemmas.

The SMII ideal skeletal reference uses analytic exponential-map derivatives and a quadratic parent-chain remainder. The active acquisition scorer combines existing and hypothetical observation constraints via positive square-root precision mixtures and ranks the worst per-vertex tolerance ratio. The previous envelope remains available. The finite search may abstain and cannot authorize a body. Six isolated numerical tests passed, including 100 random feasible pairs, actual reference skeleton candidate geometry and signed template span. Source blobs and extracted diagnostic helper matched the tested code. See SMII docs/roadmap/material_fibre_realisation_20261206.md in PR #77. Real capture calibration, provider/reference uniform correspondence, actual ROM and independent morphology and manufacturing acceptance remain open.

Prior-art calibration: Stephen Boyd and Lieven Vandenberghe, Convex Optimization (2004), section 7.5, DOI 10.1017/CBO9780511804441; Yukai Tang, Jean-Bernard Lasserre and Heng Yang, Uncertainty quantification of set-membership estimation in control and perception: Revisiting the minimum enclosing ellipsoid (2024), PMLR 242:286–298, https://proceedings.mlr.press/v242/tang24a.html. The implementation uses bounded deterministic outer envelopes, not statistical confidence or globally optimal experiment design.

## 2026-12-09 — skeletal observation kernel and surface witnesses

The existing [differential transport owner](../../DASHI/Geometry/SeaMeInItDifferentialTransportExact.agda) now carries the finite regressor collision (1,3) versus (2,2), its preservation under every skeletal-only postcomposition, direct addressed augmentation sufficiency, and exact scalar squared-span expansion. These are source-written finite proofs, not a kernel-checked continuous SMPL theorem.

The SMII analytic reference now exports the weak numerical subspace of C J_reg B, where C centres relative to the root; root-relative surface gain is distinct from raw translation. An exact kernel direction leaves every relative bone unchanged and hence the identical-rotation posed skeleton unchanged. Near-null path gains remain numerical bounds, not exact zero. The existing acquisition scorer consumes fixed-frame projected surface points and finite-domain Euclidean distances, with the exact squared-span difference remainder bounded by r^2 ||B_d||^2. The latter uses the common interval for both nonnegative quadratic increments, not a doubled endpoint budget. Twelve isolated tests passed (including prior acquisition controls); source hashes and extracted helper fingerprint matched. See SMII docs/roadmap/material_fibre_realisation_20261206.md in PR #77.

Prior-art calibration: Matthew Loper, Naureen Mahmood, Javier Romero, Gerard Pons-Moll, Michael J. Black, SMPL: A Skinned Multi-Person Linear Model (2015), DOI 10.1145/2816795.2818013. Actual licensed shape modes, surface correspondence/visibility, capture-domain calibration and independent morphology acceptance remain open. No Agda kernel execution or physical acceptance.


## 2026-12-09 — moving silhouette support and material addresses

The existing [differential transport owner](../../DASHI/Geometry/SeaMeInItDifferentialTransportExact.agda) now includes finite maximum majorization, finite list support bounds, common nonnegative remainder interval difference, an explicit switching extremum counterexample to frozen address, and interior-point non-descent plus direct addressed augmentation sufficiency. These are written finite proofs, not kernel-checked real convex geometry.

The SMII affine template support is a maximum of affine functions. For base maximizing mean slope a_* and nonnegative support gaps g_i, E(h)=max_i((a_i-a_*)^T h-g_i) lies in [0,R] with exact coordinate maximum R=max_i(r||a_i-a_*||-g_i) on the radius-r Euclidean ball. Pairwise remainder is at most R, not 2R. The existing acquisition planner now supports moving silhouette extrema, original ordered triangle barycentric addresses, and acquired calibrated orthographic foreground masks with byte provenance and explicit residual budgets. Exact foreground support uses row extrema rather than per-direction enumeration of every foreground pixel. The video owner no longer treats skeletal landmark bbox as independent silhouette evidence. Twenty isolated tests passed, including 500 attaining support-coordinate maxima, 600 mask direction comparisons, and actual synthetic mask/triangle selection. Source fingerprints matched. See SMII PR #77 roadmap for full contract, restrictions and measured results.

Attribution: Aldo Laurentini, The Visual Hull Concept for Silhouette-Based Image Understanding (1994), IEEE TPAMI 16(2):150–162, DOI 10.1109/34.273735. Support determines the convex hull, not the full silhouette or interior surface. Remaining: real scan/DensePose address binding, actual pose/visibility and uncertainty calibration, full installed CLI and licensed body, independent morphology acceptance and Agda kernel. No real capture, manufacture or ISO acceptance.


## 2026-12-09 — material-addressed UV-depth capture

The [existing material-fibre owner](../../DASHI/Geometry/SeaMeInItMaterialFibreExact.agda) now proves homogeneous shared-edge coordinate agreement for arbitrary scalar vertex values, a coincident-embedding face collision, and three-corner perspective reopening with a common cleared depth factor. Positive-depth normalization and real numerical visibility are separate obligations. Prior art: Riza Alp Guler, Natalia Neverova, Iasonas Kokkinos, DensePose: Dense Human Pose Estimation in the Wild, CVPR 2018, DOI 10.1109/CVPR.2018.00762.

SMII consumes original MaterialChart source identities, resolves DensePose-style part UVs without nearest fallback, ingests the original MAT schema with file and carrier hash checks, reopens calibrated undistorted perspective rays against the complete posed mesh, binds observed pixels and metric z-depth into the existing ScanObservation fitter, and rechecks fitted mesh visibility on both training and held-out captures. Eight isolated tests passed (including a nonzero sparse fit and an adversarial newly occluded fit), and the 20 preceding capture tests reran successfully. Synthetic 6/9/12 mm displacement recovered, unobserved vertex fixed, held-out max residual 3.15e-9 mm; no actual sensor accuracy inference. See SMII PR #77 material_fibre_realisation_20261206.md for exact source hashes, camera/atlas restrictions and diagram.

Remaining: licensed/official atlas and actual body execution, explicit cross-carrier SMPL/SMPL-X correspondence, real registered RGB/depth observations, uniform UV/pose/visibility calibration, image-only inverse and independent morphology acceptance. Agda kernel and full installed suite not executed; real personal ROM and manufacture remain open.


## 2026-12-09 — bounded calibrated RGB triangulation

The [existing differential transport owner](../../DASHI/Geometry/SeaMeInItDifferentialTransportExact.agda) now includes denominator-cleared pixel expansion, monotone depth-scaled residual budgets, squared and stacked finite camera bounds, single-ray depth non-descent and a concrete nonzero stereo-baseline cleared-ratio separation. These finite Nat proofs are source-written; real perspective/SVD and numerical validity are separate obligations. Attribution: Richard Hartley and Peter Sturm, Triangulation (1997), Computer Vision and Image Understanding 68(2):146–157, DOI 10.1006/cviu.1997.0547.

SMII uses exact perspective denominator clearing in a positive declared camera-depth domain, scales each camera block by pixel-error radius times upper depth, and encloses all feasible addressed points by a full-rank SVD ellipsoid. Independent camera groups feed the existing addressed sparse scan fit; all original pixel/depth and visibility gates are retained after fitting. Five new RGB tests plus eight addressed-capture and twenty prior capture/acquisition tests passed locally in isolated harnesses. Synthetic 3cm to 30cm camera separation changes the worst radius from 183.7277 to 18.3621mm at fixed pixel tolerance; a separate noiseless fixture recovers 6/9/12mm displacement without depth input. See SMII PR #77 roadmap for exact blobs and domain restrictions.

Open: exact common address resampling or bounded UV stencil transport, real nominal-camera error and depth-domain calibration, cross-carrier correspondence and actual same-pose observations, independently accepted morphology, ROM and manufacture. No real sensor accuracy, interval certificate, complete installed suite or Agda kernel run.


## 2026-12-09 — RTX material observation pullback and retained support

Reopened actual RTX formal PR #1588 head a805e8ae2f1bf50a4ffeb2633017f8e5985083b7 (RTXFiniteVisibilityFrontierExact and RTXRetainedTransportChartsExact) and native PR #6 head 156b9c9ef02acdfa47448ab0c112dd848afbef9c (virtual_geometry.rs positive-depth box cone). The [existing differential transport owner](../../DASHI/Geometry/SeaMeInItDifferentialTransportExact.agda) now reuses the merged RTXLightTransportRefinementExact interface, rather than importing an unmerged specialist. It preserves the full ordered hit list given an omitted-miss witness, retains material identity ties, reuses weightedEnvelopeSound for the absolute stencil coefficient mass, composes sensor and projected residual budgets, and proves nonnegative finite cross-multiplied cone necessity. Real signed cone inequalities, determinant/plane enclosure and interval-safe machine correspondence are separate proof obligations; no Agda kernel run.

SMII now transports mismatched UV stencils with exact reference offset d0 and sharp deformation remainder D||b-a||_1, retaining d0 in the depth-cleared perspective RHS. The actual original per-view addresses and pixel/depth constraints remain mandatory after existing sparse inverse. Optional swept visibility uses RTX-style candidate exclusion across the same D-domain and a target-plane volume bound plus image containment; no other candidate + strict non-grazing and in-frame margins suffice for conditional real-arithmetic visibility of that supplied opaque mesh. Numerical slack is not directed rounding. No full visibility promotion from unresolved candidates, external occluder or real camera error claims. The two new options retain the previous exact default and charge the additional full-face sweep. No new renderer dependency or SLR change.

39 isolated tests passed (19 RGB/depth and 20 prior acquisition), 200 exact sharp stencil residual attainments, 200 noisy transported ellipsoids, 9300 independent ray comparisons with no hits in that random cohort plus 101 deliberate positive occlusion cases, 100 sampled admitted non-grazing geometries. Synthetic jittered four-camera recovery max vertex error .00302223mm, prior fourth vertex fixed. See SMII PR #77 material_fibre_realisation_20261206.md for exact hashes, numerical evidence, derivation and PlantUML. Remaining: real capture/cross-carrier correspondence, calibrated error and displacement envelopes, independent morphology, actual ROM and manufacture, interval-certified numerical proof and complete installed/kernel acceptance. Future performance must use genuine old/new support and hierarchy laws, not discard unresolved candidates or claim a runtime acceleration from a broad-phase candidate count.


## 2026-12-09 — RTX RGB observer pullback and photometric capture

Actual native donor dashiRTX #6 caea98a15453846c001cebe06c3b01a2791e7177:
SpectralObserver/pull_detector, CIE and sRGB admission, PullIndex/PulledRow.
Formal donor #1588 a805e8ae RTXTransportRepresentationExact relightDefect.
The existing SMII differential owner adds finite detector-versus-canonical
target collision, calibrated additional row sufficiency, illumination-scale
collision and residual budget composition using weightedEnvelopeSound.
No unmerged import or new generic renderer owner.

SMII photometric_capture.py solves finite calibrated material-reflectance
fibre [0,1]^n with linear detector bounds and target-specific LP dual
box-support enclosures. For G rho<=h and lambda>=0, t^T rho<=lambda^T h
+sum max(0,t-G^T lambda); retains imperfect stationarity residual. Ideal
sRGB preimages reject endpoint codes; material addresses reuse existing
atlas/visibility and refuse unmatched stencils. Calibrated unshadowed
Lambertian photometric stereo provides an SVD angular normal envelope
separate from fullbright. 44 isolated tests passed (5 new); 185 synthetic
fullbright samples, 137 unshadowed normal samples, max radius .844077
degrees. No real camera/skin or morphology acceptance. Prior art:
Woodham 1980 DOI 10.1117/12.7972479; Debevec, Hawkins, Tchou, Duiker,
Sarokin, Sagar, Acquiring the Reflectance Field of a Human Face (2000),
DOI 10.1145/344779.344855. See SMII roadmap for exact hashes and scope.
Remaining: direct original-stencil conic geometry inverse, normal fusion,
actual spectral/calibration and correspondence error, real capture,
independent morphology, personal ROM/manufacture, interval and kernel
acceptance. No native RTX invocation, SLR or CI.


## 2026-12-09 — direct RGB/photometric mesh inverse

The existing SMII differential owner now includes finite cleared-centroid
and two-slope parameter recovery on a restricted fixed-xy nonnegative
graph chart, a centroid-only collision, and an explicit free-tangent
centroid+normal collision. Source-written, no Agda kernel check.
Attribution: Kahl/Hartley, Multiple-View Geometry Under the L-infinity
Norm (2008), DOI 10.1109/TPAMI.2007.70824; Park, Sinha, Matsushita,
Tai, Kweon, Multiview Photometric Stereo Using Planar Mesh
Parameterization (ICCV 2013). Continuous perspective and cross-product
normal cone, SVD/float correspondence are separate analytic obligations.

SMII direct_capture.py reuses original camera and photometric observation
owners; fixed positive-depth perspective cone on each original stencil,
nonlinear oriented face normal cone, declared displacement/regularization
policy, bounded local dense SLSQP, independent original pixel/depth/
visibility/normal holdout and existing deformation gates. No common
anchor, matched sample roster or intermediate metric sphere. Training
necessary tangent and camera rows yield conservative pairwise SVD
coordinate bounds retaining weak directions and unobserved prior.
51 isolated tests passed (7 new); distinct centroid-only tilt fixture
rank 3->5 of 9, depth coordinate bound 100->16.71146mm, tangent
coordinates remain prior-limited. 100 exact tangent collision controls.
See SMII PR #77 roadmap for analytic derivation, numerical guard,
source hashes, limitations, synthetic outcomes and PlantUML. No
full installed/whole-body, real calibration, licensed model or kernel
acceptance. Next: bounded sparse regional inversion, real calibrated
appearance correspondence and actual independent morphology, personal
ROM/manufacture. No SLR or CI.


## 2026-12-09 — sparse regional direct capture and canonical matching

Existing SeaMeInItSeparatorGlueExact.Glue.Reopen now has two original
regional consumer-factor readbacks and shared-node specialization.
Differential owner adds finite pulled observation + residual budget
using weightedEnvelopeSound, separator sum ambiguity and reopening,
necessary candidate-filter retention and conditional singleton identity,
uniform appearance collision. No kernel run or continuous proof claim.
Prior art: Paige/Saunders, LSQR: An Algorithm for Sparse Linear Equations
and Sparse Least Squares (1982), DOI 10.1145/355984.355989.

SMII PR #77 direct_capture now optionally uses regional_capture, constant
width original face factors, globally shared vertex DOFs, column-scaled
LSQR and sparse analytic Jacobian/Hessian trust-constr fallback; old
holdout and deformation/visibility gates unchanged. Regional adjoint
bound |t^T delta|<=2||w||_1+2 sum_v||t-B^T w||_(v,2) charges all
separator residual and keeps unqueried prior. Caller supplies regions.
This is sparse global solve with regional queries, not completed
hierarchical Schur or real whole-body scale. appearance_correspondence
uses calibrated canonical interval overlap and swept perspective
necessary tests, only complete finite-roster singleton acceptance;
unresolved candidates and duplicate claims retained, original UVRGBView
and final inverse gates reused. No automatic raw-image feature detector,
complete real roster or appearance calibration.

62 isolated tests pass (11 new). Connected 144-vertex 242-face 16-region
grid beyond prior dense cap, 63 shared vertices, 8550 augmented sparse
nonzeros, scaled LSQR 542 iterations, heldout pixel gates pass. Same
tilt fixture 100 -> 13.74689 mm depth bound, tangent prior unchanged.
Four-camera shuffled colour samples matched from two calibrated
illumination models; synthetic sparse reconstruction and ambiguity,
100 swept truth-retention controls. See SMII roadmap for hashes, exact
derivations, PlantUML and verification boundary. Remaining: actual
hierarchical regional/whole-body qualification, image/atlas/camera/light
acquisition and real independent morphology/ROM/manufacture, numerical
and kernel acceptance. No SLR or CI.


## 2026-12-09 — square-root coarse/fine regional inverse

Inspected RTX native aa02671df1a7879f8a3fb5cacc4a50531d30bc81
and formal f75d5ec184f33a0aff64a317cab5111f1b169745 roadmaps,
including existing PositiveSchurExact. The proposed recursive
optical refinement solve is not assumed available. Existing
SeaMeInItSeparatorGlueExact adds SquareRootSchurExact rational
orthogonal squared mass, cleared separator residual and fixed
operator signed RHS correction using existing rational ring solver.
Attribution: Demmel, Sommer, Cremers, Usenko, Square Root Bundle
Adjustment for Large-Scale Reconstruction (CVPR 2021), DOI
10.1109/CVPR46437.2021.01155. No kernel check, full matrix QR
or numerical forward-error proof.

SMII regional_schur.py implements fixed column-scaled augmented
least-squares independent interior QR, disjoint actual row support
check, matrix-free P A_s / A_s^T P separator LSQR, fixed-operator
reusable factors and selective local readback; original full
stationarity and candidate gates mandatory for fit_direct_capture.
Opt-in regional_schur=True, explicit QR budgets. Active cones
retain original sparse nonlinear solver (initialization only).
No recursive separator, KKT condensation, persistent across-fit
cache or operator-edit law claimed. Prior measurement bounds
unchanged. 67 isolated tests pass, 150 dense RHS comparisons;
144 vertices 432->189 global DOFs and iterations 542->287;
324 vertices 972->465 and 741->412. Cold timings slightly slower,
no speedup claim. See SMII roadmap for exact blobs, derivation,
PlantUML and full numerical limitations. Remaining real whole-body
and hierarchical qualification, raw-image/calibration evidence,
independent morphology/ROM/manufacture and kernel acceptance.
No CI or SLR.


## 2026-12-09 — retained operator edits and atomic capture generation

Existing SeparatorGlueExact.SquareRootSchurExact now contains rational
edited-equation residual and projected correction residual identities,
including the old residual; FixedInteriorReuse transports a validity
premise on equality of actual interior blocks. Source written, kernel
not checked; no continuous QR or machine residual theorem.

SMII RegionalSchur(previous=...) compares actual ordered local CSR
interior matrices, recompiles changed blocks, reuses unchanged QR and
rebuilds new separator slices. Solve the NEW projected residual
P'(b'-A'_s s0) for separator correction and reopen with new RHS;
local edit can affect remote coordinates. SchurCaptureResident
stages a new snapshot with reference/free/ownership identity and
rescaled separator, publishes only after original full capture gates,
exact unchanged A/scale/RHS skips separator LSQR. Active constraints
still full nonlinear solve; full assembly/binding/visibility and
readback remain, no recursive hierarchy or sublinear global work.
Positive ridge yields algorithmic initializer bound
||D(u-u*)||<=||A^T(Au-b)||/(D ridge), not physical uncertainty,
float evaluation not interval-certified.

71 isolated tests passed (4 new); 100 revised operators vs cold
and dense solutions, actual edited 144-vertex fixture reuses 15/16
blocks, iterations 328 cold ->274 retained, unchanged replay 0.
Warm/cold max vertex discrepancy 1.23e-10mm in synthetic geometry,
nonzero far-edge correction, failed holdout/QR budget leaves resident
unchanged. See SMII roadmap for source hashes, visualization,
actual timing samples and scope. Remaining recursive separator/
support-local acquisition, demand-certified correction, condensed
active constraints, actual whole-body runtime, raw image/calibration,
real personal morphology/ROM/manufacture, kernel/installed acceptance.
No CI, SLR or physical promotion.


## 2026-12-09 — nested separator elimination and bounded warm correction

Existing SeparatorGlueExact adds NestedMinimum composing two
lower-bound and realizing-readback seams into a minimizing fine
witness, FullResidualBudget adds finite omitted-component control.
No Agda kernel run; real QR/norm/error theorem separate.

SMII schur_refinement.py extends retained regional square-root Schur:
project actual regional separator columns with local fill budget,
recursively eliminate caller-supplied nested material ownership,
reverse reopen and recheck original stationarity. Upper factors
reused only on actual ordered CSR equality and surviving ID/owner
agreement. Optional initializer_tolerance_m tries warm separator
with new interiors then gradient-ranked 3,9,27,... restricted
separator corrections; FULL original unscaled ridge residual bound
required, otherwise ordinary coupled solve. Tolerance is numerical
initializer error only, not anatomy or nonlinear optimum. All original
gates retained; active cones still full nonlinear solve. No automatic
hierarchy, compact complementary-row representation or local
coefficient acquisition; full validation and global residual checks.

78 isolated tests passed (7 new), 40 random nested dense comparisons.
144-vertex fixture 432->189->69->0, 324-vertex 972->465->105->0
separator coordinates with small root QR; max coordinate differences
vs one-level <1.6e-11m. .002px edit larger fixture retains 35/36
fine and 3/4 parent QR, rebuilds root. Bounded restricted nonzero
admission only independent six-coordinate model; actual capture
unchanged replay and exact tightening exercised. See SMII roadmap
for hashes, timing limitations, fill, PlantUML and tests. Outstanding
whole-body and support-local qualification, condensed nonlinear
solve, real raw-image/calibration and actual personal morphology/
ROM/manufacture, complete installed and kernel acceptance.
No CI, SLR or physical promotion.


## 2026-12-09 — compact complementary and separator panel rows

Extend existing SeparatorGlueExact with rational PanelResidualExact
cleared two-row split retaining the constant cross residual, and
ConstantResidualMinimum finite Nat offset equivalence; no kernel run
or complete numerical QR proof. SMII compact_schur.py applies packed
Householder transforms to the existing thin Q and original local
separator/RHS, retaining complementary coordinates. Additional tall
panel QR keeps triangular rows plus coefficient-free residual norm.
No small-coefficient dropping. Existing nested readback and original
stationarity remain. New optional separator_row_mode in direct capture,
default unchanged; active nonlinear solve unchanged. Upper reuse on
actual coefficients, full panel acquisition remains. Nine isolated
exact-source operator tests pass, NOT full capture. 324-vertex
assembled operator root rows 5987->493, QR charges 2485134->644622,
median nested solve .134284->.037321s (excluding fine factor and
capture gates). 576-vertex assembled operator succeeds under same
QR budget where previous two representations refuse. Full capture
integration regression source written, unexecuted. See SMII roadmap
for exact hashes, detailed metrics, independent synthetic fixture
scope and PlantUML. No real morphology, whole-body qualification,
ROM/manufacture, kernel or complete installed acceptance. Remaining
support-local panel reuse, nonlinear condensation and actual capture.
