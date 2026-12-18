# RTX finite visibility frontier P0 — 2026-12-08

Native: [dashiRTX #6](https://github.com/chboishabba/dashiRTX/pull/6), standalone `native/` crate.
Original renderer: [dashiRTX #5](https://github.com/chboishabba/dashiRTX/pull/5), held-out receipts #3.
Formal module: DASHI/Programmes/RTXFiniteVisibilityFrontierExact.agda, source-written and not kernel checked.

## Recovered owners
Master already has RTXLightTransportRefinementExact (exact observer), RTXQuantitativeRefinementExact (composable error budget), QueryIndexedProjectionAdequacyExact (query-indexed factorisation). The new finite ordered reducer instantiates the existing exact owner for conservative candidate filtering. Recent #1584, #1585, #1581 supply observer and weighted-refinement/polynomial transport routes; #854 attributes Kajiya and separates physical transport from optimizer. Do not use exact primary visibility to promote indirect radiance.

## Decisive proof cut
- Exact integer projected AABB cone rejection: for any positive hit t*d, z>0; if zmax<=0 impossible; near-plane crossing retained; otherwise for x interval [lo,hi], f*xmax >= min(lo*zmin,lo*zmax) and f*xmin <= max(hi*zmin,hi*zmax), likewise y. This necessary condition gives missed candidate = nothing. Boundary equalities retained. Written mathematical proof; Agda integer inequality instantiation and finite machine overflow/refinement still open.
- bestAppend, survivingWinner, newFromSurvivor, newFromOldMiss are actual finite ordered folds; old and new candidate sets split into unchanged, removed, inserted. Geometry-surviving winner is a member of unchanged. If old miss all unchanged miss. If winner removed, reopen all candidates. Rank is a declared total order, not yet the Rust floating-depth/ID correspondence.
- exactFilter and repeatedExact attach the finite reducer to existing RTX exact interface. OutsideList and outsideRetains supply pointwise old/new support composition. Actual scene-record alignment including insert/delete uses miss padding; lowering and support proof still open.
- Formal remaining: closed integer/rational cone proof, disjoint rectangle partition enumeration and parent/child support monotonicity, geometry and depth producer correspondence (including stable tie), signed old/new identity alignment, native update induction and exact frame. Then secondary ray segment dependency support and actual radiance bound, error budget composition, unbiased or explicitly bounded statistical path estimator, Vulkan integer/interval lowering, resource lifetimes and local receipts. No general physically based rendering proof or runtime speed claim.

Attribution: Kajiya 1986 rendering equation DOI 10.1145/15886.15902; Wald et al. 2006 coherent grid traversal DOI 10.1145/1179352.1141913; ReSTIR GI DOI 10.1111/cgf.14378. Prior art does not prove DASHI temporal witness admission. 

## Geometry virtualization restored above primary acquisition
dashiRTX #6, native migration head 220af783887c4e3b5b278acc332583bef09edaf0. Existing master donor RecursiveRadixHypervoxel distinguishes rank, depth, relative address and placement. LightTransportFibreClosure distinguishes geometry/material/spectral/visibility/transport closure and receipt gates. dashiRTX #4 packed support oracles motivate the native 27-bit mask; no direct codec equivalence claimed.

New source RTXVirtualRadixGeometryExact:
- axisCover and axisContained: closed ternary subinterval union/containment; cubeCover constructs one actual rank-three child; placeParent/placeSuffix reuse existing typed address owners.
- groupedExact and collapseFine: concrete ordered finite fold and equal-hit collapse; geometry-to-hit correspondence still required for solid cube merging and exact front-face coverage.
- paletteSound/rgbPaletteSound: explicit endpoint inequalities imply pointwise RGB channel bound; actual machine midpoint and palette construction correspondence pending.
- knownRetains/resumeUnknown: partial acquisition preserves admitted observation; unknown not a miss.
Native implements bounded integer radix DAG, homogeneous solid/empty canonicalization, rational ray-box traversal, stable address tie, nearest-depth exclusion, packed occupancy, resumable pending prefixes, exact tile coverage, separate colour-only epsilon envelope, resident bidirectional tile incidence for ordinary primitives, and exact single-candidate constant-depth triangle coverage. Native source uncompiled. Agda source not kernel checked.

Remaining proof sequence: (1) translate signed world coordinates to Nat interval chart, exact rational slab and front-face affine corner proof, union entry and stable tie correspondence, integer overflow and canonical rounding; (2) mask/placement reachability, native stack progress induction and exact tile partition; (3) palette union/coverage/background fallback and midpoint u8 endpoint inequalities, RGB observer adequacy and explicit non-adequacy for depth/identity; (4) old/new index incidence and cap refusal completeness, local edit/frame induction; (5) mutable radix override prefix residual and multi-instance composition; (6) arbitrary mesh cluster simplification/silhouette/seam, shadow and indirect-light dependency and actual error budgets; (7) native Vulkan arithmetic, residency, acceptance. Do not infer full Nanite or physical transport from this finite cut.

Historical model counts from prior roadmap, not independently verified or rerun during migration: 1,275 exact expanded face-oracle ray comparisons, 510,000 expanded box vs 30,835 implicit node tests; 668 solid tile and 8,609 pixel controls; 32,896 scalar endpoint intervals; 10,000 triangle tile controls with 37,527 independent admitted barycentric pixels; 3,000 incidence layouts with 226,977 direct tile comparisons. No Rust or Agda receipt.

Attribution: Laine & Karras (2010), Efficient Sparse Voxel Octrees; Kämpe, Sintorn & Assarsson (2013), High Resolution Sparse Voxel DAGs, DOI 10.1145/2461912.2462024; Karis, Stubbe & Wihlidal (2021), A Deep Dive into Nanite Virtualized Geometry. Do not claim hierarchy/DAG compression as DASHI novelty.

## Ownership correction
All native rendering, virtual geometry, light transport, Vulkan implementation and renderer acceptance are owned by dashiRTX #6, not SLR. The misplaced SLR #90 was removed and closed without merging. Agda retains the existing proof sources; no theorem content changed during relocation. Native source path: https://github.com/chboishabba/dashiRTX/tree/220af783887c4e3b5b278acc332583bef09edaf0/native . Native and kernel acceptance remain pending.

## Original cheap transport goals recovered: retained K and signed causal charts
The native dashiRTX continuation through 1dd030b9ce2ffaeb7e3a26867edc3c8640a597b4 builds fixed world-space diffuse sites and actual open-segment geometry gates, Q16 nonnegative row weights, exact finite integer bounce layers, sparse reverse-row reopening, and a generation-bound retained lit view. Scene snapshots and link scans are charged; moved site-bound geometry refuses stale quadrature. Model is point quadrature, not continuous rendering-equation convergence.

New RTXRetainedTransportChartsExact: concrete Q16 row expression, StableTerm/StableRow, sumStable/rowStable, actual masked cache update and retained finite-layer equality given complete old/new support, plus arbitrary positional trit-plane support/sign round trip reusing the existing scalar ABI sign owner. No new generic transport equivalence claim. Remaining: physical segment support correspondence (including coplanar triangles), machine bounds and div-helper lowering, real contraction/tail+floor/posterior arithmetic, sparse dirty closure completeness from actual frame/edit records, finite 6-trit signed byte conversion and byte framing/tail padding, decoder atomicity, native/kernel acceptance. Existing RTXQuantitativeRefinementExact remains the quantitative authority; pointwise palette and finite graph bounds cannot assert physical radiometric quality. No Agda kernel run here.

## Superseding first-principles direction: transport representation, not fixed diffuse sites
New source owner DashiRTXTransportRepresentationSourcesExact extends the existing Kajiya registry with beam tracing, Porter-Duff, hierarchical radiosity, PRT, wavelets, dynamic interreflection, PTT, glossy probes, NeRF, neural caching, hash encoding, 3DGS and dynamic 3DGS GI. These are external precedents, not DASHI novelty; no claim of formal verification of external implementations.
RTXTransportRepresentationExact gives actual finite proofs: duplicate scalar transfer coefficient merging, homogeneous ordered affine composition, opaque tail, order-sensitive counterexample, and a baked-lighting non-factorability witness using the existing query-indexed adequacy owner. Endpoint equality alone does not imply aperture order (concrete perpendicular mirror witness).
Native dashiRTX commits d8d99cb4 / b820eb20 implement exact bounded integer planar mirror-word charts and scalar material polynomial/ordered alpha algebra. Exact ray aperture and occlusion correspondence still need Agda integer/rational machine proofs; coefficient approximation, full word coverage, volume/splat geometry projection, continuous radiometric error, and native/GPU execution remain unpaid. Preserve LightTransportFibreClosure gates and RTXQuantitativeRefinementExact; do not turn old Q16 diffuse restrictions into universal physical assumptions.


## Discrete-to-wave weld and actual RTX lowering (2026-12-08)

Preserve the original physical transport objective; coherent field propagation is a further representation, not a replacement of incoherent radiance, specular unfolding or PRT. For a complete future-equivalent finite state s (including coherence mode, frequency, direction, polarization, material and geometry generation as necessary), aggregate amplitudes before applying the outgoing linear operator. For A the field propagator and Gamma the source mutual-coherence matrix, Gamma_out=A Gamma A*; detector intensity follows projection, not prior to it. Different incoherent modes add powers, not amplitudes. Nonfactorability: +1 and -1 have the same intensity but interfere with a +1 reference to give 4 and 0. Cancellation of a complete current-state sum does not license deletion of its dependencies under future edits.

New native wave_chart.rs implements checked Gaussian-integer complex aggregation on a supplied layered graph, retained prefix and transactionally recomputed suffix, plus weighted incoherent-mode power. For a graph with V vertices and E edges the forward propagation visits E edges and initializes V states; graph acquisition, integer bit growth and storage are separate. Forty repeated two-edge layers represent 2^40 histories with 80 edge evaluations, but this is a structured abstract control, not a physical scene speedup. Suffix replacement currently clones and validates the entire chart; work count is propagation only. A new angular_spectrum.rs supplies actual geometry-derived coefficients for a uniform periodic sampled transverse plane: A=F^-1 diag(exp(i z sqrt(k^2-kx^2-ky^2))) F, forward-decaying evanescent branch, radix-2 FFT O(N log N), O(N) transfer storage. No arbitrary geometry or continuum error receipt. Use actual DASHI resident Fourier owner for GPU lowering, not another FFT architecture.

Proof sibling RTXCoherentTransportExact.agda (PR #1588): original integer-pair carrier, scalar and quarter-turn linearity, complex multiplication by composition and sum, path-family aggregation theorem, phase-observation negative control. Source-authored only; Rust and Agda not compiled. Independent local Python model: 2000 exact graph/edit comparisons with explicit path enumeration; 384 finite plane direct-DFT vs NumPy FFT comparisons, max absolute error 1.5120243089790736e-14 and norm nonincrease in these fixtures. Not exact-head Rust or GPU tests.

Reverse from actual rendering P0:
1. Acquire beam/patch and direction/frequency state support with existing virtual geometry, optical chart and visibility frontier; extend to oriented planes and curved surface interval cones. Use region-to-region wave tracing (Steinberg/Pharr 2026) as direct comparator. For planar separable regions use sampled spectral chart; elsewhere derive local diffraction/scattering blocks with certified support and residuals. No supplied path-word enumeration as final acquisition.
2. Compose physical coefficients: calibrated optical path lengths, Fresnel/Jones interfaces, diffraction and angular transport, quadrature, spectral/polarization/coherence observation. For perturbation delta length, phase chord <= min(2,k|delta length|); for amplitude A and residual r, | |A+r|^2-|A|^2 | <= 2|A||r|+|r|^2. Sum certified field errors before intensity; account for cross terms or demonstrate incoherence. Periodic FFT requires padding/aliasing/window/continuum and rounding bounds; no scalar-to-vector Maxwell promotion.
3. Preserve reverse incidence of zero sums, old/new geometry support and every contributing operator, use actual defect identity Delta psi_next=A_new Delta psi + Delta A psi_old and sparse downstream propagation. Retained suffix implementation is only a first exact control, not full sparse update.
4. Lower resident hierarchy/frontier and FFT/sparse matrix blocks to Vulkan compute. RTX-capable devices use KHR ray query/pipeline for unresolved geometric witness acquisition; Polaris gfx803 uses compute BVH or advertised software RT only after capability and stability admission. Separate hardware traversal, shader coherence/SER, cache/reservoir baselines, and graph contraction. Include transfer acquisition, updates, memory, all GPU synchronization/presentation, p50/p95/p99 and matched quality; no hidden oracle.
5. Compare ordinary GI with optimized RTXPT (SHaRC/ReSTIR/SER) and compute software BVH; compare wave optical fixtures against direct quadrature and generalized-ray/elliptical-cone prior art. Native/proof kernel then local hardware qualification; no CI, no SLR changes. Do not claim full renderer completion or generic exponential savings.


## Regional acquisition and signed reopening continuation — 2026-12-08

Native region_transfer.rs derives the diffuse coefficient enclosure for parallel facing source/receiver rectangles at positive gap z. For every receiver point the source integral of V z^2/(z^2+|x-y|^2)^2 is enclosed by outward Q40 integer bounds; 1/pi remains separate. At blocker height t the entire segment footprint is ((z-t)R+tS)/z; strictly disjoint footprint proves clear against that blocker, full containment by one blocker proves blocked, otherwise unresolved. All blockers in the admitted model must be opaque rectangles parallel to the source/receiver in the open slab; unsupported geometry refused. Source subdivision splits largest bound width first without sampling any individual ray; all leaves are summed with disjoint interiors; budget exhaustion returns the enclosure and tolerance_met=false. Receiver-wide variation can prevent convergence, requiring receiver subdivision. Q40 arithmetic, finite coordinate range, and integer cell minimum limit remain explicit. No general oriented/curved/BRDF or multiple scattering claim.

wave_chart.rs now adds SparseResident: fixed-topology edge-slot weights and input edits, indexed outgoing dependencies, exact per-edge new product minus old product, sparse destination sums, retained zero/cancelled contributions, staged publication on arithmetic success. Topology insertion/removal outside existing slots requires rebuild; all layers are inspected and ordered maps incur cost; edge counts are not total time. No GPU run. Source-authored Agda operatorDefect/unchangedEdge in RTXCoherentTransportExact and projected segment monotonicity plus finite sum enclosure in RTXRegionalTransferExact. Continuum integration, signed translation, integer range and native correspondence still open; no kernel run.

Local independent Python model (native/tests/model_region_defect.py): 28,800 rational pointwise kernel enclosure comparisons, 1,800 regions; 4 fully blocked / 3,154 clear / 417 mixed individual blocker cases. 1,200 simultaneous source and coefficient edits match independent full small integer-complex replay at every layer; 57,315 affected edge visits vs 168,000 dense edge visits. This is an executed source-equivalent model, not exact-head Rust or GPU acceptance. No claim of universal speedup. Python complex values in this bounded fixture represent small Gaussian integers exactly.

Next single acquisition chain: (1) use shared projected support to construct receiver subdivision, indexed old/new blocker edit reopening, and source coefficient assembly into retained transport rows; (2) extend the source/receiver chart to general oriented geometry with conservative support and affine/interval quadrature; (3) acquire coherent regional kernels using existing sampled angular spectrum for separable planes, low-rank Helmholtz/Fresnel blocks with certified residual on eligible regions, and generalized-ray/elliptical cone acquisition from attributed Steinberg/Pharr where unresolved; (4) connect directional BSDF, material and coherence fibres, actual radiometric observer budgets and resident Vulkan FFT/sparse operators; (5) run native and Agda then target GPU matched-quality acquisition/update/total-frame comparisons. Existing prior-art sources and native/proof ownership retained. No SLR or CI changes.


## Hyperfabric endpoint demand pull — original observer-conditioned transport weld (2026-12-08)

User-origin architecture: a pixel is the endpoint of a resolution-limited transport fibre/bundle, not an isolated point ray. Pull sensor footprint, time/spectral/angle and error demand backward through ordered interactions; return physical contributions forward. Original owners inspected: master Docs/bridges/ObserverConditionedTransport.md, DASHI/Physics/ObserverConditionedTransportBridge.agda, DASHI/Core/ConsumerRelativeReductionKernelExact.agda (stepCommutes, observationFactors, consumerFuturePreserved, ExactResidualReopening); Hyperfabric #1291 e637a9a2725d54ae538f9cc8be342d12a4db8d17 DASHI/Biology/SelfIndexingHyperfabricTetrationExact.agda (typed Path, transport, residualAt, resolutionAt), DASHI/Codec/IndexedCubeHyperfibreExact.agda (typed walk, endpoint/residual agreement and terminal reopen; explicitly no cross-index time law). Do not equate all optical footprints with the selected 3/6/9 cube or assume path-order commutation. No unmerged donor imports.

Existing optical_chart fixed mirror word and affine aperture proof is the exact first geometric carrier: pull an entire sensor tile through the composed unfolded transform and intersect each ordered aperture; retain clipping, blocker incidence and rejected/unresolved support. General oriented geometry, aperture crossing, glossy/volume branches, caustic singularities and coherent interactions require certified additional regional branches, not a single ray or monotonic resolution assumption. Local footprint differential J and covariance J Sigma J^T (linearization only); curved/nonlinear map remainder bounded or refine. A magnifying mirror may demand finer source detail; rough reflection may reduce angular bandwidth, but small bright/occluding features or phase can remain observable. Source LOD is not fixed by projected area alone. Classical prior art: Igehy, Tracing Ray Differentials (1999), DOI 10.1145/311535.311555; Amanatides cone tracing (1984); Akenine-Moller et al., Texture Level of Detail Strategies for Real-Time Ray Tracing (2019), https://research.nvidia.com/publication/2019-03_texture-level-detail-strategies-real-time-ray-tracing ; Akenine-Moller et al., Improved Shader and Texture Level of Detail Using Ray Cones (2021), https://jcgt.org/published/0010/01/01/ ; Boksansky et al. refraction ray cones (2021), https://research.nvidia.com/publication/2021-08_refraction-ray-cones-texture-level-detail ; Veach path-space measurement/adjoint transport (1997). The distinctive candidate weld is persistent future-safe residual-bearing indexed transport and acquisition, not invention of footprint tracing or adjoints.

Native wave_chart.rs 3d68367baa2824b09d1d8e9d0fd7d07f0a53942d: PullIndex builds incoming incidence on an immutable acquired layered chart; endpoint pulls exact bilinear detector row c back using c_i=c_(i+1) A_i, without evaluating source amplitudes or enumerating path words. Structural edges/sources include all reachable zero slots and cancellation, coefficient support only nonzero entries; observe acquires only nonzero coefficient source values. source_error_bound uses checked integer sum ||c_j||_1 eps_j. Fixed-chart row identity follows associative/distributive finite algebra (existing RTXCoherentTransportExact); Hermitian adjoint equivalent after conjugating row; amplitude detector followed by power, not an intensity-linear assertion. Separate independent coherent modes. For operator changes, old/new incidence must reopen even presently zero coefficients; row cache must be bound to chart version and observer; returned rows are snapshots, not dynamically invalidated objects. Build and acquisition cost included, not omitted. Local independent small Gaussian-integer model: 1200 exact detector equalities and 1200 L1 residual inequalities; 19912 structurally reached edges vs 150000 complete edges on seeded n=16, depth=5, 25 edges/layer random fixtures. Python model only; no native compiler or Agda/kernel/GPU execution. No full scene speedup.

Error control for fixed operator Y=<g,L>: local unresolved source block B with certified residual norm eps_B incurs <=||g_B||_* eps_B; sum over blocks and add operator, quadrature, geometry and coherent intensity error. Coherent detector intensity uses |a+r|^2-|a|^2 bounded by 2|a||r|+|r|^2. Pullback of observer sensitivity through operator adjoint gives resolution-weighted dual demand; structural support still needed for future edits. For joint observers use max/weighted norm or shared row subspace with certified residual; no per-pixel duplicate row explosion. Observer-equivalence only under declared query/action horizon; future changes reopen fine residuals. Next concrete weld: source-owned pixel/tile footprint and multi-bounce exact aperture clipping, geometric source region address and conservative weighted bounds before evaluating source texture/material; share overlapping demands across pixels, use indexed old/new edits, low-rank/coherent regional kernels and GPU resident sparse operators. No dense current-frame reference oracle, no SLR or CI.


## Full-pipeline virtualized transport / source-directed coarse section access (2026-12-08)

User-origin clarification: Nanite-like virtualized resolution across physical transport, not polygons alone. Compare Epic Nanite virtualized geometry and working with Nanite content (screen-driven hierarchy), virtual textures and Lumen as distinct established systems; classical Igehy ray differentials, NVIDIA Akenine-Moller ray cones, Suykens/Willems path differentials (https://graphics.cs.kuleuven.be/publications/PATHDIFF/), hierarchical radiosity and multiresolution operator representations are prior art. Not a claim of invention of screen-space LOD or complete engine replacement.

Do not rebuild pullback/sheaf machinery. Master inspected LocalFibreHyperfabricExact (TypedHyperfabricCore vertex/edge stalks, compatible sections, local refinement and ordered crossings); LocalGlobalBundleGluingExact (StageValuationBundleAtlas.BundleSheaf compatibleLocalFamilyGluesAndRestricts); JInvariantSheafHyperformAdmissibleDescentExact (ChartRestrictionCategory, PresheafInterface, CompatibleOverlap, admissible gluing and Base369 coarse/fine self-pullback); earlier #1291 indexed residual reopening. Coarse optical section is a consumer summary over a cover, not literally a sheaf by mere nesting; restrictions and overlap compatibility must be witnessed. Pullback of demand, pushforward/aggregation of measured contributions, gluing of compatible local sections are different maps. Existing native virtual_geometry.rs radix-3 shared DAG and observer patch/palette certificates remain the geometry owner. No new ontology.

For affine footprint F, observer sample spacing h and map Jacobian J, source footprint axes scale with singular values of J times h; allow direct coarse filtered source accesses at corresponding footprint resolution, not an arbitrary point downsample. Nonlinear remainder, anisotropy, texture/BRDF/spectral variation, visibility and coherence can require further refinement. Joint pixel tile demand must retain distinctions among endpoint samples unless certified equivalent; don't conflate tile average and per-pixel image. For linear fixed transport, local block mean xbar is sufficient if observer weight is constant there. In general sum g_j x_j = xbar sum g_j + sum (g_j-gbar)(x_j-xbar); bound the latter by Cauchy-Schwarz or certified residual norms, retain signed cross terms and ordered interactions. A coarse source summary is an addressable section and optional residual/child references, not a request to compute descendants each frame. Source summary construction/cache/edits and traffic charged separately; if only raw fine source is available, direct coarse query is not free.

Native optical_chart.rs commit 03635ab923e877a5cc7085c7d681ce43c48f9fd7 + private footprint accessor followup: uses existing affine whole-tile admission, final unfolded reflection chart and exact rational corner coordinates. pull_source_box supports continuous uniform rectangular direction footprint (caller provides actual edges, not inclusive pixel-centre semantics), fixed axis-aligned mirror word, fully visible emitter perpendicular to z, source square 3^depth and integer texel boundaries. Affine constant Jacobian yields exact uniform source box mean, constant mirror throughput applied as rational at end. Refuse mixed visibility, oblique emitter, fractional boundary or invalid depth. SourceBox.filter traverses only boundary radix nodes, directly reads source-owned RGB sums for fully contained nodes, never their descendants; budget failure refuses rather than inventing result. Source callback must supply exact sums on same emitter/version/texture with parent=sum of nine disjoint children; range check is NOT provenance validation. Returned numerator/denominator exact. Native Rust fixture mirror z=3, emitter z=-3 virtual z=9, depth8 full 6561^2 footprint uses one source callback if summary exists; one child region also one read plus hierarchy tests. Not a general physical observer or arbitrary fractional filter. Source model independently executed locally: 1500 random aligned rectangle sums match summed-area direct reference, 204671 summary reads vs 1146807 fine texels, 13 root accesses depth0..12, 500 exact reflection coordinate controls. Model only, no rustc/cargo or Agda/GPU acceptance. Actual source hierarchy generation, revision binding, shared multi-endpoint frontier and update invalidation still to wire.

Next: source-owned hierarchical sections (lazy/direct coarse producer or prefiltered persistent source with versioned parent-child compatibility; no dense reference runtime input), geometric footprint selection per endpoint/tile, shared demand union with restriction and exact overlap-safe ownership (avoid double counting); upgrade to fractional/anisotropic and general oriented/curved/BRDF/wave operator bounds; old/new support and cache invalidation; low rank/coherent and resident Vulkan lowering. Computational optimality at matched observer fidelity remains P0, Shannon subordinate. Benchmark Nanite+Lumen/optimized RTXPT where appropriate, source build and presentation included; no universal subpixel or polycount-independent theorem. No SLR or CI.


## Correction: pre-existing multiscale transport and restriction owners (2026-12-08)

Supersedes any wording implying that restriction, reopening, scale-indexed operators, or observer-conditioned multiscale transport need to be invented. Master and target-branch source audit: DASHI/Core/MultiscaleMDL.agda owns project/lift/project-lift, ResidualCodec and join-split, KernelTower.project-kernel; DASHI/Foundations/StratifiedResolutionTowerExact.agda owns inverse systems, movable coarse/fine cuts and stratified fibres; DASHI/Core/CoarseFineRelativeFibreExact.agda owns exact reopening and coarse dynamics/consumer factorisation; DASHI/Foundations/RecursiveRadixHypervoxel.agda owns arbitrary-rank addresses, coarsen/fineBlock/joinAddress/SubSuperVoxel, SiblingAggregation, CrossObjectJoin; DASHI/Core/ApproximateMultiscaleNaturality.agda owns bounded scale commutation and additive metric error; src/DASHI/Physics/ObserverConditionedMultiscaleTransport.agda (blob 2e5d10b2ed5099bd6e4b8b7152f6a0b8b569765a; same on target) already owns MultiscaleObserverSystem, projection-is-observer-equivalent, ObserverConditionedResidualMDL, ObserverKernelTower and CrossFrameMultiscaleTransport. Its observation stability is a supplied premise, not a physical fidelity theorem. DASHI/Programmes/RTXLightTransportRefinementExact.agda owns iterated observation-preserving refinement. Existing weighted averaging/pullback/orthogonal split owner DASHI/Analysis/WeightedCoarseFineOrthogonalExact.agda (df48ffeb, target available) and DASHI/Physics/Common/CoarseDynamicsCommutatorExact.agda (bc05d2ff, target available) own adjoint pair, P,Q, zero residual mean, orthogonality, defect square and neutral-residual implies exact commutation. Preserve their original Mallat, Bogachev, Kato-Ponce, Feshbach attribution. Fourier #1576 at 723c632ef195246907b1ed9fb4d1ed90f606ff7c actual GeometricFourierCoarseFineMaskExact proves arbitrary finite constant-weight sum factorisation and exact sum/tail reopening; donor not silently imported.

Native existing transport.rs Kernel already has contractive RGB diffuse recurrence, layer access, infinite_model_error_bound, refine_to_error with paid row budget and admission, sparse geometry/emission update and LitView delta publication. virtual_geometry.rs native rank-3 DAG, optical_chart.rs whole-tile aperture and SourceBox direct coarse summary, operator_chart.rs ordered composition and scalar factor groups, wave_chart.rs finite sparse and endpoint pull, angular_spectrum.rs FFT diagonal propagation remain owners. None alone establishes a complete multiresolution light-transport engine or direct access to every coupled scale.

Concrete source instantiation (Agda commit aec89cd55526f45606a826a613635a3e9f11cd98, DASHI/Programmes/RTXTwoCellOperatorInstanceExact.agda): reuse original weighted two-point averaging and DefectControlledSquare on actual arbitrary rational 2x2 linear transfer A=[[a,b],[c,d]]. With R=(1/2,1/2), L=(1,1)^T, A_c=RAL=(a+b+c+d)/2, exact RA x=A_c R x+((a+c-b-d)/2)*((x1-x2)/2). Uniform-source defect neutral gives existing exact commutation theorem, original averagePullback supplies liftRestricts. Source-written, not Agda kernel accepted. Local independent Python Fraction exhaustive 5^6=15625 cases a,b,c,d,x1,x2 in [-2,2] passed; 10800 had nonzero commutator residual. Neither local cargo nor Agda available; no GPU/CI. No native code change in this audit. General linear identity R_out A x=(R_out A L_in) R_in x+R_out A(I-L_in R_in)x; source/target scale may differ; do not drop cross-scale couplings or assume composing compressed steps equals compressing full composition. Existing owner identities govern this; physical operator acquisition, actual weighted norms and persistent source summary generation remain unpaid.

Actual remaining RTX P0 narrowed to: (1) connect source-owned versioned physical summary producers to existing direct hierarchy addressing, (2) construct actual coarse transfer blocks and certified off-diagonal/commutator residuals from geometry/material/wave, with independent spatial/angular/spectral/time indices and no dense-reference runtime oracle, (3) unify native shared demand/old-new incidence and sparse update across existing owners, (4) qualify native and formal source, resident Vulkan, matched-quality total cost versus optimized RTX/Nanite+Lumen comparators. No new generic formalism, no SLR. Computational optimality remains controlling, information/MDL subordinate.


## P0 actual source-owned sections and coarse regional physical transfer (2026-12-08)

Reuse existing restriction/lift, residual and mass-enclosure owners; no replacement abstraction. SourceTexture in native/src/optical_chart.rs (d481d582514845ed3eaa8d2d85c2adaa6fd1b879, followup 4d22d42f6e6d598474096ff22d3f2777008945e3) specializes existing virtual_geometry backward-only grammar to rank-2 uniform/9-child sections. Bottom-up exact integer sum for intrinsic height h; at placement depth d>=h scale by 9^(d-h). Source-owned exact summary, not a caller-supplied unverified callback. Query directly follows the addressed prefix; uniform nodes terminate early, no fine materialization. SourceTexture.edit_texel path copies one placed texel's ancestors, not every occurrence of shared grammar; <=depth+1 appended sections, generation increments on actual change. Explicit capacity, no GC yet, source construction O(grammar size), no claim cheap acquisition of arbitrary unstructured textures. SourceResident borrows immutable optical Chart, owns SourceTexture, compiles each fully admitted aligned footprint through existing SourceBox.filter. Per-batch cache deduplicates exact source-cell reads, per-endpoint disjoint covers preserve distinct weights and outputs; reverse incidence on source cells. Edit probes only changed texel's ancestor addresses, stages signed numerator replacements for each affected endpoint, then commits source path and rows. No geometry rechecks needed for source-only edit. Geometry changes require releasing resident and rebuilding; fractional/oblique/mixed visibility still refused. No claim of multi-chart global cache, adaptive observer footprint acquisition, or old/new geometry delta qualification. SourceBatchWork separates geometry counts, cover tests, references, unique reads, actual node visits; edit reports new nodes, lookup counts, old visits, affected rows. Initial grammar construction not measured in reported model work.

Native region_transfer.rs 792889db09fbff1d2b65c71d49cfb419654ee942 acquire_textured consumes the same source-owned texture. Parallel facing rectangles, integer-aligned piecewise constant RGB source, opaque parallel blockers, fixed geometry. For each cell area a and nonnegative exact source mean m=sum/count, existing regional Q40 bounds l,h enclose a times pointwise kernel extrema; weighted integral belongs to [floor(l*m),ceil(h*m)]. This is valid for arbitrary correlated fine texture and transport weights, not a mean-field substitution. Source mass zero or wholly blocked gives exact zero (blocked requires no source read). Best-first 9-child refinement by maximum channel interval width; budget returns sound non-admitted interval if needed; unit-cell residual and receiver variation can prevent tolerance. Receipt contains source generation, geometry/blocker work, source reads and visits, tolerance. Source placement mapping supplied by caller; generation is local, no cross-owner receipt authentication. Integral omits 1/pi like original region owner, byte radiance units, no general BRDF or multi-bounce claim. Quotient/remainder multiplication avoids intermediate product overflow; existing bool conversion made explicit. Existing formal RTXRegionalTransferExact extended fe8b3bd51a9ef49f999814c435b6420809045d90 with MassPoint, massTotal, weightedTotal, massLower/massUpper/massEnclosure reusing scaleBound and mergeCoefficients. Finite nonnegative numerator proof, not continuum or fixed-point lowering proof; source-written, kernel unavailable.

Independent local Python script native/tests/model_source_weld.py 8ad9d1197210ac5993f258c696e5e15660654311 mirrors DAG placement/cell sums, single-leaf edits and exact rational regional point quadrature. Actual run: 120 ensembles, 2400 initial plus 19200 after edits = 21600 endpoint sum equalities; 960 edits; 96713 initial source-cell references vs 54509 distinct within-batch cells; 3473 affected rows vs 19200 full row updates. 400 regional fixtures with 800 coarse/fine enclosure comparisons to independent four-point-per-texel quadrature, 31 completely blocked roots. Not continuous quadrature accuracy or compiled Rust/GPU performance. No cargo/rustc/Agda available, no CI or SLR changes.

Next same-object P0: fractional/anisotropic source footprints, source section range/phase and weighted spectral error, direct low-rank coherent regional operator acquisition, shared receiver/operator demands and old/new geometry incidence (including zero dependencies), resident Vulkan lowering and matched-fidelity measured compute frontier. Current two physical consumers share source representation, not yet a unified complete physical operator graph. Keep source build/memory/update/presentation cost explicit; no dense rendered reference runtime input. For coherent field, source RGB sums alone insufficient; use original signed/complex wave and Fourier owners, not a scalar radiance substitution.


## Literal physical optics reconciliation and coherent regional acquisition (2026-12-08)

Recovered original optics owners on master: DASHI/Physics/Optics/GeometricalOpticsRefractionLensPrismExact.agda (Snell/critical/dispersion/lens receipts); FresnelAngularSpectrumPropagationExact (same-geometry, wavelength, distance and field validity receipts); DiffuserPhysicalForwardWeldExact (same detector encoder); FourierPixelBidirectionalExact (phase/intensity separation, finite quadrature); OpticalPhenomenaKernelBridge (physical regime/material/boundary source ledger); DASHI/Physics/Closure/LightTransportFibreClosure (geometry/material/spectral/visibility fibres, mixing modes and closure gates). StationaryPhaseMirrorGratingToyReceipt canonical compiler uses unit placeholders; not a numerical physical implementation. Do not conflate candidate receipts with solved optics. Closed donor PRs #1111 (6a8476fe), #1272 (c008ef39), #1475 (97522840) inspected. #1111 body reports real Waller PSF source H finite audit (44/44 numerical depth rank, condition 255.2689), not all-scene injectivity. #1272 source finite phase-sensitive Fourier control; #1475 actual script scripts/check_optical_moire_full_maxwell_propagation.py (blob 97a4d1793e016a65d8e4bbf50c648c5fba4831e7) constructs longitudinal E, B=k×E/omega and checks all four vacuum Maxwell residuals, selected synthetic parameters, not measured device calibration. Original optics authors retain attribution: Dev and Shen DOI 10.1038/s41377-026-02533-w; Glauser et al DOI 10.1038/s41586-026-10681-7. Active Fourier #1576 at 723c632e owns selected outputs/radix/Fourier rechart; no silent transplant or duplicate production FFT.

Native angular_spectrum.rs 2830c10f8ace6e400c5787a6748a9a2d5f1a63cc adds RegionalWave on the same scalar physical wavelength/distance carrier, distinct free-space half-space vs existing periodic PlaneChart. First Rayleigh-Sommerfeld kernel H=-(1/2pi) d_z(exp(ikr)/r), exp(-i omega t), z>0; classical source context https://doi.org/10.1515/nanoph-2020-0348 and https://arxiv.org/abs/2111.06951 ; Fresnel/Bluestein comparator https://doi.org/10.1038/s41377-020-00362-z ; directional low rank is prior art https://www.sciencedirect.com/science/article/abs/pii/S0021999111001021 . Coaxial parallel rectangles; dimensionless q=kz, s=|x-y|²/z², normalized RS after removing carrier exp(iq) and scale k/(2pi z) is exp(iq(sqrt(1+s)-1))*(1/(q*(1+s)^(3/2))-i/(1+s)). Fresnel normalized kernel -i exp(iq s/2). Exact phase distance remainder z+s_phys/(2z)-r=s_phys²/(2z(r+z)²)<=s_phys²/(8z³), s_phys=|x-y|². With S=max s, base normalized pointwise error <=1/q+S/(1+S)+min(2,q*S²/8). Separate source/receiver quadratic chirps and cross exp(-i(t_x u_x v_x+t_y u_y v_y)); degree m Taylor remainder <=tau^(m+1)/(m+1)! with tau=t_x+t_y, t_j=q*a_j*b_j for normalized half widths and normalized coordinates in [-1,1]. Rank upper count (m+1)(m+2)/2, geometry-only minimal degree within this expansion and max_degree<=32, tau<=16, q<=1e12. Refuses when tolerance cannot be paid; no global optimal rank claim. Source moments acquired once in O(Nr), observer O(r) per endpoint, carrier and physical normalization restored before returning amplitude. Source currently finite already acquired complex weighted samples, not source-owned multilevel moment generation yet. For analytic pointwise kernel error epsilon, field error <=epsilon*(k/(2pi z))*sum |weighted source amplitudes|; intensity error 2|approx|e+e². This is analytical exact-real error evaluated in f64, not outward rounding certificate, continuum quadrature, arbitrary visibility, or vector diffraction validation. Near-field/large-angle/high-rank fallback must use existing physical producer or further certified geometry subdivision, not pretend zero. No claim that free-space RS equals finite periodic FFT.

Native angular_spectrum.rs 1a69713c35053e3b0bf9707fe939936012fe2700 adds VacuumModes, directly supplied TE/TM coefficients and selected Fourier bins, same signed_bin/Complex/fft2 owners. For K=(u,v,w), w=sqrt(1-u²-v²) outgoing or positive imaginary evanescent; s=(-v/t,u/t,0), p=s×K, t=hypot(u,v), normal-incidence basis explicit. E=a*s+b*p, cB=-a*p+b*s; K·K=1, K·E=K·cB=0, K×E=cB, K×cB=-E in complex bilinear algebra. No division by kz, grazing allowed; no physically unsupported deletion of evanescent modes. Forward phase/decay; direct selected endpoint O(M), grid inverse original FFT for six components, normalized spectral coefficient convention explicit. E electric norm squared not general irradiance. Homogeneous monochromatic vacuum, selected source spectrum supplied, no full material Maxwell solver, arbitrary scene acquisition, or sparse truncation error theorem. #1475 tangential-field method divides by kz for propagating support; TE/TM parametrization removes grazing singularity when TE/TM are the source coordinates, not an assertion arbitrary tangential source can be inverted.

Local independent executed models: native/tests/model_regional_wave.py commit d228480dd793125e3d9f1ea57bc559f5719e1918: 208 admitted /32 refused geometric cases; 638976 kernel pair checks, 9984 coherent endpoint checks; max detector error/bound 0.24652786942502092; median rank 3, range 1..325. Dense pair count 638976 vs 252784 source+endpoint moment terms (2.52776x count ratio, not timing; some admitted high rank cases more expensive, no optimal cost selection yet). native/tests/model_vacuum_modes.py 5621505c2a808afac9325249e0d60c23ddab3098: 3127 mode checks (1878 propagating,23 grazing,1226 evanescent), 960 direct vs FFT endpoint checks; max normalized Maxwell residual 1.3068811661203087e-15, max complex component endpoint discrepancy 1.120344752080919e-12. Python/NumPy controls, not native execution. Formal RTXCoherentTransportExact extended 3b21133c6018f97fe488270d0cdb24ad0a43d2f8 with rational phase numerator identity and vector double-cross first-component polynomial identity (cyclic rest), source-written not kernel accepted; no analytic norm proof claim. No rustc/cargo/agda available in current container; no CI or SLR changes.

Next P0: integrate geometry-side source phase/moment producers and radix restriction, persistent cross-region source moments and chart revisions, optical fractional/anisotropic footprints and actual Snell/Fresnel material and aperture admission, receiver hierarchy and mixed coherent/incoherent observation with declared detector model; use actual work-cost selection including fallback for high ranks; old/new geometry support; Vulkan resident Fourier and sparse execution, local exact-head compilation and matched-fidelity timing. This advances scalar regional and selected vector physical acquisition, not a completed optical pipeline. Continue original no-dense-reference and full side-info computational optimality target.


## P0 source-owned coherent moment restriction, signed edits, and same-target cost selection (2026-12-08)

Reopened #6 at 4c402fc1 and #1588 at 7d40a4bb. Reuse previous literal RS/Maxwell angular_spectrum owner, existing SourceCell radix address, RecursiveRadixHypervoxel, MultiscaleMDL/CoarseFineRelativeFibreExact and Fourier #1576. Existing BishopExponentialBinomialCoefficientExact (blob 9a859cd7) and BishopExponentialCauchyProductExact (117a4bd2) own general binomial/exponential coefficient machinery, not a ready native wave moment producer. External provenance: Engquist & Ying, Fast Directional Multilevel Algorithms for Oscillatory Kernels, DOI 10.1137/07068583X; Fast Directional Algorithms for the Helmholtz Kernel, https://web.stanford.edu/~lexing/Wave07Long.pdf ; classical multipole moment-to-moment translation and polynomial Fresnel methods, https://opg.optica.org/ol/abstract.cfm?uri=ol-47-15-3776 . Not invention of FMM, polynomial diffraction or binomial translation.

Native angular_spectrum.rs caf57c81055ca803bec68e136f4411919713eed3: MomentSource uses immutable backward-only complex uniform/branch grammar, caches normalized unchirped polynomial moments M[p,q]=mean(f*u^p*v^q) on reachable (grammar node, placement height), local coordinates texel centres in [-1,1]^2, plus mean abs(f). Child local coordinates map via u_parent=(2i-2)/3+u_child/3 and analog y. Parent M is mean of 9 translated children; affine-power coefficients generated by multiplication recurrence, separable translation T_x M T_y^T, no expanded source scan for compressed grammar. Each summary holds (degree+1)^2 complex values, degree<=24, depth<=12, 2M cached complex values budget, actual translation terms and cache hits reported. Same aligned SourceCell directly reads local moments and L1. Does not identify a complex mean with a nonnegative radiance mass. Source grammar construction is paid; arbitrary dense field can have large grammar/cost. Native moment producer shares address convention, not yet a common generic RGB/complex DAG implementation.

RegionalWave.moments_from_section contracts the unchirped moments with Taylor source-chirp polynomial exp(i*(a_x*u²+a_y*v²)), a_j=q*width_j²/2, tau=sum a_j. Minimal chirp degree within stored degree/range (cross degree+2m<=source.degree), real-phase Taylor tail eta<=tau^(m+1)/(m+1)!. Chart cross error epsilon already bounds original normalized RS-vs-separated model. Product correction <=eta*(1+epsilon) since cross polynomial magnitude <=1+original cross tail<=1+epsilon. Final analytical field bound=(epsilon+eta*(1+epsilon))*mean_abs(f)*total_quadrature_weight*k/(2pi z). Restores common phase, retains complex signed sums. Explicit total equal-sample quadrature weight and caller weld cell physical centre/half widths to chart; not a general off-axis chart or continuum quadrature guarantee. Cached moments independent of wavelength/receiver geometry; chirp contraction paid per query, no per-texel visit. RegionalMoments is immutable snapshot; after edit caller must reacquire, no automatic invalidation yet. Analytic bound evaluated in f64 excludes machine roundoff; not certified outward interval.

Native d4b5e814cd38875e6c555c8fe98d9a5cf32bcc4f adds MomentSource.edit_texel: local placement path-copy, stage all ancestors, update each local M by delta_f*u^p*v^q/9^h, recompute L1 from nine children, checked capacity/generation, preserves unchanged shared placements. At most depth+1 new sections and depth*(degree+1)^2 corrected moment coefficients, no subtree re-evaluation; repeated f64 signed updates require roundoff/refresh policy, old sections retained (GC pending). No multi-chart dependency graph automatic refresh. observe_regional_batch selects same finite free-space RS direct versus separated using arithmetic term-count proxy min(NP,r(N+P)) among admitted routes; direct fallback evaluates literal normalized RS with stable sqrt phase difference, refuses invalid range. No periodic FFT substitution (different target), no hardware-calibrated cost optimality, direct branch model_error=0 excludes numerical and quadrature error. Native unit tests authored, not executed.

Independent local Python/NumPy model native/tests/model_coherent_source.py 5d9ad42d1bfe12be8bdb0f059c8b44ab1ffc1e35 actually run: 60 source grammars, 87120 coefficient comparisons, 300 subsection queries, 360 root signed edit comparisons, 480 scalar diffraction endpoints; max coefficient discrepancy 1.6504651808933464e-15, max detector error/bound 0.061201281564592355. 894 initial cached summaries vs 110700 represented texels in small fixtures (different cost units); uniform depth8/12 9/13 summaries for 43046721/282429536481 represented texels, exact normalized mass and second moment controls. Model checks root edits, native placement path-copy source-written with unit test, not independently native executed. No claimed walltime speedup. Formal RTXCoherentTransportExact d11fa610eb518d3ccd9fe75781bebdc8d72ed017 adds arbitrary-degree rational affine coefficient evaluation recurrence coeffsExact (Horner, evalScale/evalAdd/evalAffine) and fixed linear momentSourceEdit reuse. Source-written, kernel unverified, full 2D weighted gluing + analytic bound + rounding correspondence separate. No cargo/rustc/agda available, no CI/SLR.

Next P0 actual remaining: bind section physical placement and source generation to shared chart demand/resident invalidation; off-axis regional coherent expansion and subdivision (keep literal RS target, no periodic substitution), full weighted gluing and analytic/machine error lowering; fractional optical footprint and physical Snell/Fresnel materials; unify source and geometry incidence across optical/diffuse/coherent and temporal operators; resident Vulkan selected Fourier/sparse transport, exact-head acceptance, calibrated cost selection and matched-fidelity end-to-end benchmarking. Source hierarchy and scalar regional acquisition are no longer unimplemented; keep computational optimality controlling, no dense reference runtime oracle.


## P0 complexity comparator — NVIDIA RTXPT 1.9 / RTXDI 3.2 and existing Fourier/Helmholtz owners (2026-12-08)

Do not claim NVIDIA is inherently superlinear in output pixels: with fixed internal/display ratio, bounded per-ray traversal/shading, bounded path and reuse work, and scene-update costs no larger than O(n), RTXPT can already be Theta(n) for explicit frame output. Distinguish display n, internal m, traced fraction f, primary/delta prepass work, path/shadow rays, cache-update paths, acceleration structures, light sampling, neural reconstruction and presentation. Source: https://github.com/NVIDIA-RTX/RTXPT/blob/main/Docs/Design.md and https://github.com/NVIDIA-RTX/RTXPT/releases ; November 2026 https://developer.nvidia.com/blog/whats-new-for-game-developers-ai-animation-and-rtx-tools-2/ (RTXPT 1.9 / RTXDI 3.2). Main path pass f in {1/4,1/2,3/4,1}; primary and pure delta continuations are in separate V-buffer prepass; SHaRC update one path per 4x4 internal block, early cache termination. Not a universal ray count or speed. ReSTIR and cache reuse, adaptive light sampling, SER, OMM, CLAS / Mega Geometry, DLSS-RR count as baseline, not omitted. Strong adjacent research comparators: https://research.nvidia.com/labs/rtr/publication/wang2026levelofdetail/ (LoD-aware path reuse, July 2026); https://research.nvidia.com/labs/rtr/publication/wang2026gradient/ (gradient-domain reuse); https://research.nvidia.com/labs/rtr/publication/lin2026restirptenhanced/ ; https://research.nvidia.com/labs/rtr/publication/steinberg2026pathintegral/ (wave region-to-region elliptical cones). No claim these are all integrated in one shipping pipeline.

Hyperfabric target T = O(n + setup/H + paid edit work + paid unique frontier acquisition + sum of retained application costs), H amortization horizon. For a finite observer/source DAG, topological application with constant-size payloads costs O(V+E+n); variable ranks and bytes must be charged, as must graph/index acquisition and exact old/new invalidation. A full screen radix-9 tree with L leaves has (9L-1)/8 nodes, but that alone does not bound joint source-receiver interactions, rank, lookup cost or path branching. Genuine P0 theorem: at declared error, sum of weighted paid interactions, discovery and updates <= C*n over declared admitted scene family/horizon, C independent of hidden fine G. More useful than claiming a different exponent: physical work can be O(k+delta) with k<<n on reusable scenes, while explicit output remains Omega(n). Lower control n=1, arbitrary G independent unseen contributors needs Omega(G) raw acquisition absent aggregates/change receipts. No unconditional optimality.

Recent owners inspected: dashi_agda #1576 723c632ef195246907b1ed9fb4d1ed90f606ff7c (selected Fourier, mixed radix, conductor/quotient, CRT/chirp and rechart); dashiCORE #5 ef87b6813d204cd4d52a68ce25ac0fa4ea9e1d17 actual gpu_dashi_selected.py (literal backward CT DAG, deduplicated stage predecessor addresses, preserves consumer order, conservative metadata/traffic selector vs full + gather, dense inputs still needed for one generic Fourier output), gpu_dashi_cached_query.py (retained exact tensor/extension partition binding), gpu_dashi_spectral_delta.py (balanced-trit tensor phase/sign prediction plus explicit sparse corrections; not ordinary cyclic complex FFT, make_receipt scans source unless producer supplies changes). docs/DASHI_FOURIER_NATIVE_P0.md and formal roadmap include resident Vulkan, strict VkFFT gate and extracted host constructor tests; no compiled GPU speed claim. Existing selected FFT and resident plans should be reused, not a competing FFT; direct field selected modes, low-rank regions and periodic FFT are costed alternatives only when same target/boundary/sampling held. Dense arbitrary N-input Fourier remains O(N log N) conventional route; selected output cut can be O(N log(2+k)) upper for bounded radix balanced transform with k outputs (sum live nodes <= sum min(N,k*b^j), not necessarily optimal and full metadata plan creation charged), one fresh arbitrary output Omega(N). Known sparse changes d and retained k output bins admit O(d*k) correction and exact cyclic shift phase O(k) (ordinary complex floating implementation needs numerical qualification, existing tensor trit delta distinct). If quotient factorization or support reduces actual input to q, cost depends on q, not original N, under exact source-owned receipts.

Helmholtz master DASHI/Physics/ShiftDiscreteHelmholtzSurface.agda blob 45f20bd0 defines finite negative Laplacian eigenmode and residual, and ShiftWaveRefinementHierarchy blob 0dfe9421 gives 3-to-5 embedded stencil consistency on lifted fields. Not continuum outgoing Green's function, general spectral completeness, high-frequency directional FMM or residual stability. Combine literal physical RS/Maxwell optics and recent Fourier owners; need same discrete operator, boundary/radiation condition and stability (norm of inverse or suitable goal adjoint), source/receiver block directional residual and total interaction count. Near resonance small PDE residual need not imply small observer error. Off-axis phase extraction around centre separation d, H=(I-uu^T)/R for norm Hessian, u=d/R; after linear plane-wave demodulation remainder <= |h|²/(2*(R-|h|)) for |h|<R; directional admissibility k*diam²/R controls rank; must also retain amplitude and source/receiver residual, and near interactions. No proof of global linear high-frequency Helmholtz solve.

Benchmark ledger: same resolution and observer error, same hardware where supported (software compute path on RX580 separately from Blackwell hardware RT; no hardware parity inference), same assets/materials/visibility and edit stream, same output and temporal latency, cold vs amortized memory/traffic/setup, prepass and AS/light setup, actual ray/visibility queries, unique section acquisitions/edge/coeff work, cache updates, full GPU timestamps and output bytes. Compare RTXPT 1.9 with real subsampling/SHaRC/RR plus RTXDI 3.2 ReSTIR PT configuration independently where applicable; geometry LoD and wave research separate matching targets. Sweep G at fixed n, n at fixed physical field, roughness/bounce, source rank, disocclusion and lighting edit, frequency and geometry separation; compare median and worst tail and matched-fidelity reference. No runtime dense reference oracle. No SLR/CI or implementation/performance execution in this comparator audit.


## ReSTIR / LoD source formalization and deterministic-first geometric supersession (2026-12-08)

Original source inspected: Yu-Chen Wang, Markus Kettunen, Daqi Lin, Chris Wyman, Lifan Wu, Shuang Zhao, Real-Time Level-of-Detail Rendering with ReSTIR, SIGGRAPH 2026, DOI 10.1145/3799902.3811100, https://research.nvidia.com/labs/rtr/publication/wang2026levelofdetail/ . Full paper pp.3–5 Eq(1–6), Algorithm 1, Sec4.4 inspected including rendered pages. Credit Chao 1982 weighted reservoir sampling; Talbot et al 2005 RIS; Bitterli et al 2020 ReSTIR DOI 10.1145/3386569.3392481; Lin et al 2022 GRIS DOI 10.1145/3528223.3530158; Liu et al 2025 reservoir splatting and original hybrid shift. The Wang paper holds each object's LOD fixed within a frame to keep a common path space; it acknowledges per-ray footprint selection but does not implement that generalization. Primary and reconnection vertices use instance/UV and partial bijective correspondence, greedy closest unmatched pair for overlapping UV inverse sets, auxiliary UV BVH, Jacobian product of local differential surface-area ratios. These are source contributions, not DASHI inventions. Reported RTX3090 1080p equal-time comparison, not a DASHI benchmark.

Existing master owners rechecked: DashiRTXAdaptiveTransportSourceAtlasExact, AttributedSourceCore, IndexedCubeGeometryChartExact (reversible Chart and liftSquare), ConsumerRelativeReductionKernelExact, MultiscaleMDL, weighted coarse/fine and existing physical chart/residual carriers. No existing ReSTIR-specific master search hit; do not introduce a new generic chart ontology. Formal DASHI/Programmes/RTXReSTIRLodExact.agda 453b130a72e1d88d7660774e7158d99415b66770 reuses AttributedSourceCore and IndexedCubeGeometryChartExact.Chart over a common admitted canonical U, proves inverse and composition using original decodeEncode/encodeDecode, finite rational conditionalTerm and conditionalExpectation by termwise probability-weight cancellation, residualSplit and areaTransport. Premises: probability*total=target*corrected factor, target*reciprocal=1; input UCW, support coverage, positivity and normalized sampling law must separately hold. Not a continuous GRIS or unbiased-renderer proof. Source-written, Agda kernel unavailable.

Native restir_lod.rs 62fb7a173bc2f40491cfed4b892c2d5eefe9e3c4, exported 8f2721a29820c8ebea5ddb598b17b6d43619838d: finite source-supplied UV point fibres, instance grouping, positive discrete area measure. match_uv enumerates candidate edges within each group, sorts by squared distance and canonical frame-order ID tie-break, consumes greedily equivalent to repeated closest pair; forward/reverse maps same retained matching, explicit unmatched and candidate-edge budget. Discrete area ratios new/old with exact u64 numerators/denominators, not a continuous tangent or geometry producer. Cost O(sum a_g b_g log(2+a_g b_g)) plus group/index costs; full point-list scan paid. match_sections keyed by source-owned instance, UV, sheet; rejects absent/duplicate identity, no pair-distance searches, O((A+B)log(A+B)) BTreeMap construction/lookups, not constant total setup. Both are finite samples, not mesh intersection/UV inversion nor physical visibility admission. Common canonical chart only on admitted support, not forced identity of merged or missing surface sheets. Pairwise inverse does NOT imply compositional coherence: exact tie-free 1D example three two-point sets A=(0,1), B=(0,3), C=(1,3), same UV group; greedy A->B and B->C preserve index, A->C swaps. All four distances distinct within each pair. Thus stable canonical sheet or residual-aware overlap is stronger than independently rematched partial bijections; not a defect in paper's stated pairwise reuse goal.

Reservoir::new constructs cumulative integer weights w_i=target_i*factor_i, common factor denominator D, rejects positive factor/zero proxy conservatively, exact u128 checked weight sum; estimate selects with caller-supplied uniform ticket, binary search, evaluates only selected signed integrand f, returns rational W*f/(D*target_i). All-zero refuses; not uniform RNG, no full continuous UCW producer or actual ReSTIR PT integration. Conditional expectation=sum f_i*factor_i/D regardless candidate correlation; unconditional unbiasedness requires correct source UCWs, support/MIS normalization, conditioning, shift and physical target. residual_estimate adds separately acquired exact baseline, uses signed residual integrand. Continuous deterministic-first control variate I=integral g + integral(f-g), proposal q>0 on residual support, variance (integral (f-g)^2/q - (integral(f-g))^2)/M for iid fresh draws; zero residual implies exact zero variance, smaller residual may reduce variance but not automatically with arbitrary q. Use exact regional transport first, then bound remaining defect or sample only unresolved support with correct density. Never drop a currently zero/cancelled structural dependency. A coarse approximate geometry is not automatically an unbiased estimate of finest scene: retain same-target difference, fresh support for unmatched branches, correct area and path Jacobians, visibility/material changes and source revisions. No claim deterministic approach beats full ReSTIR universally.

Actual local independent Python Fraction execution: 1200 candidate lists, 1159 nonzero lists, 2318 exact conditional expectation checks (ordinary and residual), 41 all-zero cases, 24 exact-baseline zero-variance cases, 1500 finite greedy-vs-sort matching controls, reciprocal area factors, unmatched support negative control. Reproduction native/tests/model_restir_lod.py 525d53a8fd1194862c9444e307abe3b343ea934d. Separate exhaustive search gave tie-free three-level counterexample above. Rust/Agda unavailable (command lookup), no compiled/GPU/CI/SLR acceptance. Model tests not continuous paper reproduction.

P0 weld rather than generic reinvention: persistent physical chart IDs and independent resolution selection for each observer and operator; use same-source restriction/weighted commutation residual and common underlying measure, avoid all fine candidate enumeration by source-owned sections; use retained chart version/old-new support to update only affected regional operators. Adaptive residual policy: direct exact or bounded regional operator, then geometric subdivision or corrected ReSTIR on unresolved support; cost selection includes baseline acquisition, proposal generation, Jacobians, visibility, all retained dependencies, statistical variance and deterministic bias separately. Shared hierarchical screen/source dual traversal with charged joint frontier and actual rank; no universal pixel-linear proof. Compare against actual Wang/Falcor or RTXDI ReSTIR baseline, including UV BVH and native prepass, at matched finest-target observer fidelity, same assets/edit sequence and device where possible. Continue Helmholtz directional phase, existing selected Fourier and physical optics, native GPU execution and calibrated frontier benchmark. Do not divert into constructing a full standalone ReSTIR renderer before core P0 geometry acquisition.


## Joint source/observer frontier — deterministic residual-first physical acquisition (2026-12-09)

Reopened native #6 at 861067af and formal #1588 at c98befc9. Reuse original virtual_geometry colour frontier and primary tile_index conservative old/new incidence, optical_chart SourceTexture and SourceCell, existing region_transfer geometry kernel and outward Q40 mass bounds; no replacement tree or rendering equation. ReSTIR remains separately attributed residual estimator, not a required main-pass operation.

Native region_transfer.rs d491ab5df0dc0191ddaa715de572bcaec717aef4 introduces acquire_joint on the SAME parallel-plane diffuse kernel z²/r⁴ (1/pi omitted), opaque parallel rectangular blockers, source aligned piecewise constant RGB and receiver inclusive integer point lattice. Refactors existing visibility/cell to receiver-parameterized cell_at, no geometry cloning. Pair task = receiver rectangle P x source radix cell B. Source split replaces task with nine disjoint source cells; receiver split replaces with two disjoint integer-sample rectangles (not continuous pixel-area filter). Shared receiver tree nodes created once; retain pair interval at its receiver node, sum ancestor contributions once after traversal; compact disjoint patches with RGB bounds, actual width admission flag, source generation. All source-only sum reads deduplicated per acquisition via BTreeMap; geometry/blocker tests paid per pair. Fully blocked pair reads no source. Pair width allowance floor(tolerance*source_cell_texel_count/root_texel_count); at any receiver the terminal source cells partition source, sum allowances <= tolerance. If budget/irreducible point prevents admission, retain valid bound and report failure where final patch width > tolerance. No silent drop or statistical substitute. Budget reserves pending pairs so full cover completed even when cap reached. Depth-first size-based split heuristic, not optimal policy. Bounds are continuous source integral enclosures for admitted piecewise constant source and point receivers; no general BRDF, receiver-area, multiple bounce or wave result. Source geometry mapping supplied, not validated against external texture identity. All source and geometry borrowed immutable during acquisition; receipt is snapshot, no automatic cross-frame persistence, old/new edit propagation or ReSTIR invocation yet.

Exact structural accounting: with s source splits, r receiver-pair splits, visited pair count J=1+9s+2r, terminal pairs L=1+8s+r. Distinct receiver nodes V<=2n-1 for n integer receiver positions; shared source reads U<=J; actual cost charges J geometric tests, blocker tests, J ordered-map references O(log(2+U)) each, source hierarchy visits, V once-through interval accumulation and eventual n output writes. Unlike per-pair pixel materialization, accumulation is O(J+V) fixed RGB arithmetic; cannot infer J=O(n) from receiver tree bound. Need bound total weighted pair work and index/lookup costs, and prove independence of hidden fine source complexity on declared family. Replace map lookups with costed direct/address cache where admitted, not assume O(1). Pair budget is cap, not fidelity success guarantee. Pointwise tolerance is width, so midpoint error <= width/2 if expressed exactly. For residual sampling, a bound on integral alone does not certify pointwise control-variate integrand or sampling support; derive actual same-measure integrand/UCW and source provenance before integrating restir_lod.

Independent Python Fraction model native/tests/model_joint_frontier.py c73a73de3f7eb8fff1b7aa38d58fabbf3d0ee3b6 executed in local runtime: 180 synthetic scenes x four budgets (720), 6848 exact point-centre quadrature enclosure comparisons and receiver covers, exact disjoint receiver/source texel partition enumerated for each small control, 46856 pair tests, 43662 nonblocked source references vs 7279 unique cache addresses within acquisitions, 21159 unresolved terminal-pair stops including irreducible leaves. 256/4096/65536/1048576 receiver samples in structural far-field family (gap=10*side, fixed 9x9 source, absolute Q40 width tolerance 2^40) each admitted at root with one pair and one source summary; geometry changes with receiver extent and signal decreases, NOT fixed-scene or relative-fidelity scaling, model checks root inequalities only, no dense output generation. Model calculates mass from dense small fixtures, cache counts not wall-time or compiled source visits. Formal RTXRegionalTransferExact 39ea3bcbe06abd69f6d79ac0550860c21c02fee1 adds Budgeted/PointwiseCut, addBudgeted/sumBudgeted and cutAdmitted using existing Enclosed/plus and Nat addition monotonicity. Source splits add, receiver selects one child; geometric selection and partition proof, area-share floor theorem and machine correspondence remain separate. Written proof source, not kernel accepted. Local tool preflight no cargo/rustc/agda; no native compiler, GPU, CI or SLR run.

Next P0: persistent joint pair receipts with source and geometry versions and old/new blocker coverage, affected source ancestor propagation and interval correction/reacquisition; direct-index cache and cost-based source-vs-receiver split selection; extend same frontier to existing optical and directional Helmholtz/Maxwell/Fourier owners with physical error budgets; derive same-target signed residual integrand and proper support/measure for optional ReSTIR, no sampling where admitted deterministic bound suffices. Need actual fixed-scene scaling sweep at matched absolute and relative/display tolerance and matched RTXPT/ReSTIR, native/formal compile, Vulkan lowering and end-to-end measurements. No universal pixel-linear claim.


## Resident joint transport — old/new support, source edits and fixed-scene density (2026-12-09)

Supersedes the previous nonresident joint-cut statement. Controlling prior owners rechecked: native region_transfer.rs (joint geometry/mass acquisition), optical_chart.rs SourceTexture (exact source summaries and path-copy edits), tile_index.rs (old/new conservative incidence), wave_chart.rs (retain zero dependencies), formal RTXRegionalTransferExact and its mixMono/Enclosed/PointwiseCut. No new generic renderer or alternate transport law. No subagents available; reasoning, visual inspection, native changes, Agda changes and independent verification executed directly. Scope is the existing parallel-plane diffuse model with rectangular opaque blockers, aligned nonnegative RGB source and point receivers. ITIL/ISO/NIST/quality/accessibility goals used as traceable change ownership, explicit scope, validation and risk controls; no standards certification claim.

Native region_transfer.rs commits a6a6c01a73eae24e972fca387fb2a3ab98ac3f51 and 37003382da06d72465df7365b5968fc024a83485 retain the actual terminal pairs, geometry-only Q40 kernel bounds, exact mass cache and receiver node local totals. JointResident owns region and SourceTexture; public publish returns source and geometry generation, current per-patch width admission, and charges receiver tree traversal. Source texel edit probes only its placed radix ancestors, updates every cached ancestor including nonterminal cache entries, and replaces affected live pairs using exact signed mass delta and outward-rounded multiplication. Blocked pairs remain retained, with no unnecessary source read. On blocker deletion/unblocking the current source mass is acquired if missing. Source transaction preflights capacity/generation, stages changes, then commits. The duplicate old-texel lookup through the original SourceTexture edit API is charged; no geometry re-evaluation on source edits. Geometry edits validate replacement/deletion/insertion, clone/validate blocker list (paid), use the original acquisition task tree as a support index, and re-evaluate only leaves whose projected footprint intersects old OR new blocker at their respective planes. Parent footprint encloses descendant footprints; pruning disjoint parents cannot hide changed child. Exact interval endpoint replacement total-old+new, not subtraction of uncertain actual radiance. Geometry/source generations are local to owning resident, not global identity. No new all-pair matching or external dirty mask. Fixed cut may become inadmissible after edit: publish reports this; explicit refine currently REBUILDS the cut, not yet local re-refinement. Publication remains O(V), explicit dense output O(n). Native test source 20d279c7df2f505ce904eb03140d752114bbc977 covers blocked-zero edit then unblock, mixed replay and fixed physical density; native compiler unavailable.

Formal RTXRegionalTransferExact commits 39767fc52dd469b4367b9dd500f58c63ba261ceb and 6549f6c812c19bcc31a50d5b12053d470550a287 add missBelow/missAbove (actual mixture monotonicity), outsideUnion (Boolean visibility unchanged on both misses), replaceBalance, zeroReopens and removeRetained/replaceExact (exact Nat subtract-and-replace when the old term belongs to total). No new postulate, solver or generic interface. Source-written; Agda kernel not executed. Full native correspondence and cross-channel source identity remain separate.

Independent exact model native/tests/model_joint_resident.py commit 270c26d92cb96a544dbd5a0e8c3307ca5276eebf, blob 75e8a3b12f2b7da6e8268aa3b6ac614ea11465ea verified identical to locally executed script. 72 scenes, 432 source + 432 blocker edits (864 mixed edits), 51252 full fixed-cut pair replay equalities, 4960 independent rational centre-quadrature checks, 4000 projection checks; critical blocked-zero source edit then unblock PASS. Source affected pairs 2370 vs 25626 full terminal-pair visits; blocker affected pairs 3538 vs 25626 full pair reacquisitions; support traversal 8353 nodes vs 44940 full tree nodes, 1488 pruned subtrees. These are logical counts from one scalar exact model; cache lookups, blocker records, actual shader operations, memory traffic and publication not claimed free. Prior model_joint_frontier.py 720 traversals / 6848 point checks and model_restir_lod.py 2318 expectation /1500 matching checks rerun PASS. No native GPU or Agda/Lean kernel acceptance, no CI/SLR.

Stronger fixed-physical-scene density control: physical receiver [0,1]^2, source [0,9]^2, gap 100, radiance 100, no blocker. For n samples per axis use integer unit 1/(n-1), source extent 9(n-1), gap 100(n-1). The geometry/kernel area integral is invariant under this uniform unit conversion: area scales lambda², z² scales lambda², squared distance squared scales lambda⁴. Integer root Q40 interval exactly [862435181100,890604418500] for all n=16,64,256,1024,4096 (256 through 16777216 receiver samples). Relative width versus lower endpoint 0.03266244005035986; fixed width tolerance <=5% of lower. One pair test, one source summary and one compact patch throughout; no changing physical distance or vanishing signal. Absolute model width constant. Structural analytic count on restricted smooth fixed scene, not rendering time or arbitrary scene scaling. This is actual progress toward physical acquisition independent of output sampling density. Both explicit presentation and arbitrary-scene worst case remain separate.

P0 next: (i) locally reopen only invalidated terminal interactions when new bound no longer meets tolerance, with exact partition and budget transfer; (ii) integrate costed directional Helmholtz, selected Fourier and optical refraction into the same region-demand support and version system without duplicating owners; (iii) derive same-measure residual integrand/support before optional ReSTIR; (iv) native compiled acceptance, resident Vulkan and matched-fidelity RTXPT/ReSTIR benchmarks with scene complexity and output density varied independently. Status: current implementation and formal source conditional/sourceBacked (not leafClosed/paid); independent model checks executed. No universal O(n) proof and no NVIDIA performance superiority claim.

Formal owner: [RTXRegionalTransferExact.agda](../../DASHI/Programmes/RTXRegionalTransferExact.agda). Native companion documentation: https://github.com/chboishabba/dashiRTX/pull/6 .


## Local refinement of retained physical interactions — 2026-12-09

Reopened native #6 at 23c4e9d1 and formal #1588 at bf2b23df. This replaces the prior limitation that refine rebuilt the entire joint cut. Reuses JointResident, JointCut, SourceTexture, PairSupport, PointwiseCut and existing retained-addend replacement. No new generic architecture.

Native region_transfer.rs c4caa8b0cabe117e9f0dbff90f5775c50c8a0f97: JointResident.refine(max_pairs) now grows the existing support tree within a TOTAL retained-tree capacity (<=1M), not a new-test quota; smaller capacity never evicts existing cut. The previous cold rebuild remains explicitly named rebuild. Pair slots stable for all unaffected interactions; first child reuses removed parent's pair slot, other children append. RetainedPair stores the acquisition task index. BTreeSet source incidence allows local removal/reinsertion. Ordered dirty set contains only refinable pairs whose local width exceeds the area-share allowance; initialized once on build, updated when source/geometry edits replace a pair and when new children are installed. A split stages all child geometry bounds and exact source sums before removing the parent, then updates receiver local totals, task tree and reverse incidence. Binary receiver split selects one child at each receiver; radix source split adds all nine children. Receiver nodes are shared if already split. No full cut scan/rebuild during refinement. Explicit counters for candidate inspections, new pair tests, blocker tests, summary references, reads/visits, new receiver nodes and pending refinable pairs. Per-split transaction, not an atomic transaction spanning multiple completed splits; an error restores pending candidate(s), preserving completed splits. Queue uses stable slot order and the existing span/budget heuristic, not an optimal work selector. A pair can exceed its local area allowance even if final summed observer width passes; this conservative queue may overrefine if invoked anyway. Publication is authoritative for global admission and still traverses receiver tree. Source edits don't retrace existing geometry; subsequent refinement pays new child geometry. Empty queue does not imply tolerance success (irreducible leaves). No coarsening, physical phase/wave integration, or universal linear bound claimed.

Formal RTXRegionalTransferExact.agda ec84a50e6ced0de39a3200e990b3da424de526e4 extends the actual PointwiseCut evaluator with local context substitution, monotonic allowance replacement, value equality under same physical contribution, and localCutAdmitted. AreaShare/counts/quotas/sumScaledQuotas/floorSharesFit establish integer floor budget conservation by cross multiplication, arbitrary finite lists, with exact partition count and parent quotient upper inequality supplied. Receiver quota selection is not a sum across disjoint receiver regions. These proof terms are source-written, kernel-unverified; native product partition correspondence remains an obligation, independently tested below.

Independent local Python exact model native/tests/model_local_refine.py fd8bc840d93960da80f2a854ce3705069e4d1e05, corrected literal rounding regression at 06b8a3c8ca4095237d9e99afe195fa3eb8d196ed (blob 629543130903dd690c13783c0e1c7b66028aef8a matches executed local bytes). 60 scenes x five rounds = 300 rounds, each source and blocker edit then local refinement at varying budget; 627 splits, 1807 new child evaluations, 4341 unchanged previously locally admitted pair comparisons, 8692 full same-cut pair replay equalities, 698 independent exact rational quadrature enclosure comparisons, 147330 exhaustively enumerated product-domain entries without omissions or duplicates. Initial existing-tree node count summed across rounds 11378; not an equal-final-cut cold-rebuild benchmark. Model reconstructs its candidate list and uses FIFO, whereas native retains ordered dirty slots; no native queue/performance acceptance inferred. Independent 20000 randomized integer floor budget partitions and SymPy replacement identity also passed. Visual generator native/tests/visual_local_refine.py c2558784b35b7c71b9fd2bdcd33d856aaa5c1dd6 rendered and inspected locally: eight receiver positions x 81 source texels; 22 retained pairs before, seven locally over-budget, six splits /19 new child tests /35 retained pairs after. Fifteen locally admitted pairs unchanged; new children may remain unresolved. The plot shows product coverage, not physical rendered pixels.

New genuine numerical obstruction: literal native-range Q40 scene, point receiver, source [0,3]^2, gap 2000000, unit RGB. Parent interval [2,3]; splitting source into nine unit squares gives summed interval [0,9]. Both enclose the same physical integral, independent outward rounding enlarges width from 1 to 9. Executed exact integer Python control and authored Rust regression b98697918e43b31945ad37858dd686845e86fa24. No unconditional monotonic interval-width claim; final publication checks actual width. Next highest-alpha numerical weld: retain parent envelope as a current-generation constraint or use exact/higher precision accumulation before outward rounding, compare cost and invalidation accounting. Do not intersect bounds belonging to different physical generations.

Remaining P0: costed tighter bounds and local coarsening/re-admission; directional Helmholtz and selected Fourier integration into the actual resident frontier; optical refraction and general visibility; same-measure residual-only ReSTIR; native/Vulkan compiled acceptance; matched-quality NVIDIA comparisons. SourceBacked/conditional, not kernel-paid. No subagents, CI, SLR, native compilation or Agda/Lean kernel execution. Standards are design/process targets, not certified compliance.

Formal owner: [RTXRegionalTransferExact.agda](../../DASHI/Programmes/RTXRegionalTransferExact.agda). Native companion [PR #6](https://github.com/chboishabba/dashiRTX/pull/6).


## Generation-safe receiver envelopes and admission-aware refinement — 2026-12-09

Reopened native #6 at 70f47f0d and formal #1588 at 0df21a58. Repair actual Q40 nonmonotonicity in region_transfer.rs; reuse ReceiverNode/JointCut/JointResident and formal Enclosed/Budgeted. Point receiver, source [0,3]^2, gap 2000000, unit radiance: coarse [2,3], nine independently rounded child contributions sum to [0,9]. Retain both constraints rather than presuming subdivision tightens rounding.

Native 16ccdd4a405f0a0e6d790f504e43b10f985b1f63, c908e651adeeaa18845021f5d0ffac19fa3070cf retain an optional ReceiverEnvelope on receiver nodes. A snapshot bounds COMPLETE source contribution for every sample in that node, not an extra additive local term. Before local refinement with available capacity and pending candidates, walk existing receiver leaves, intersect raw accumulated bounds with inherited valid constraints, snapshot effective bounds at leaves. Appended descendants restrict the same complete observation. Publication sums current local terms first, intersects applicable ancestor envelopes at final receiver leaves. Both source and geometry revisions must match within owning resident; any actual edit conservatively invalidates ALL old envelopes by tag mismatch, without tree clearing. Rebuild discards envelopes. Contradictory constraints refuse admission and count conflicts; raw data on conflict is diagnostic, not certified. Counterexample publishes [2,3] after raw sum widens to [0,9]. Non-widening across same-revision local refine rounds, not arbitrary cold rebuilds or changed states.

If all receiver leaves pass, return without new geometry tests even with locally excessive pairs. Mixed admission: reverse receiver-node fold marks a region if every current descendant leaf passes; defer locally excessive pairs contained there, leaving them indexed for future revisions. Appended nodes not covered by snapshot admission array are conservatively not skipped. RefineWork charges snapshot_nodes, snapshot_patches, admission_fold_nodes, candidates, admitted_candidates_skipped, envelope_checks/conflicts and actual pair tests. Publication O(V), snapshot/fold O(V) per attempted refinement round, O(V) retained envelope memory. Sparse source/blocker edits retain existing accounting; envelope invalidation global/conservative. Local constraint repair across changes, repeated-admission fast path, coarsening remain opportunities. Native regressions 8f79ba57 and ca5d1260 cover global quota excess and mixed admission; nested same-revision refinement, both invalidations, conflict tests authored but not compiled.

Formal RTXRegionalTransferExact.agda abecb000a416bac52269b2065ec2ec8c4c7626ea extends Enclosed with common-value meet, containment in both arguments, preservation of Budgeted allowance, same-owning-physical-function revision transport. Common-value equality supplies nonempty intersection, not just numeric overlap. Same receiver restriction and native generation correspondence remain separate; source not kernel accepted.

Independent Python model native/tests/model_receiver_envelopes.py ee26e4af2bbc42608efed823911aba83a62def37, blob 875cf9de3abd08bfef3d5a54a0d7fd29db614629 matches executed local bytes. 36 scenes, 108 revision checks, 216 rounds, 2676 exact rational centre-quadrature containment + non-widening comparisons, 125 already-admitted round skips (not necessarily all dirty), 516 splits/1438 child tests. Random ensemble had zero strict tightening versus raw current intervals; literal Q40 counterexample does tighten [0,9] to [2,3]. Stale source and geometry controls and global-admitted/local-quota fixture passed. Additional independent mixed fixture (source [-3,0]^2, receiver row 0..15, gap 10, source first texel 255 and rest zero, tolerance SCALE/10, initial capacity 90) exhibited one refinable candidate in admitted region and one unresolved; native selective test authored, not executed. Model uses scalar resident and FIFO local refinement, no native queue/performance or continuous quadrature accuracy claim. Visual generator 0aab90a590b4cca96014f8311c012a35eb909fb1, blob 51821d32c44cdc8b6e090d48f5442012f4acff56, rendered and inspected. No native/Agda/Lean execution, CI, SLR or subagents. SourceBacked/conditional, not leafClosed.

Next P0: local coarsening and bounded cost selection, retain/correct useful constraints across localized revisions without stale evidence; directional Helmholtz and selected Fourier integration into resident frontier, physical refraction, same-measure residual-only ReSTIR, Vulkan execution and matched-fidelity NVIDIA comparison. Do not endlessly optimize restricted diffuse model at expense of cross-carrier/native gates. Standards remain traceable design/quality objectives, not certification.

Formal owner: [RTXRegionalTransferExact.agda](../../DASHI/Programmes/RTXRegionalTransferExact.agda). Native companion [PR #6](https://github.com/chboishabba/dashiRTX/pull/6).


## Directional curvature admission — 2026-12-09

The directional source/receiver product cut in angular_spectrum.rs previously
used a rank-one constant remainder after extracting the exact selected phase.
Keep that owner and fallback partition; first try rank one, then six
phase-weighted moments (1,x,y,x²,xy,y²), then subdivide if neither error
allowance fits. No alternate physical kernel, dense FFT or source expansion
is required for the shared radix grammar. Native commits f1aa4923 and
a53e278f; formal sibling 69479b67 in RTXCoherentTransportExact.agda.

Let R be centre distance, q=kR, u the transverse unit-direction components,
d=(receiver offset-source offset)/R, l=u.d, t=actual distance/R,
a a bound on |d| with a<1/2, b=1-a and H=|d|²-l².
The exact remaining distance e=t-1-l=H/(t+1+l). Since t≥b and
1+l≥b, e≤a²/(2b), and |e-H/2|≤a³/(2b).
The normalized kernel after carrier extraction is
A(t) exp(i q e), A(t)=1/(q t³)-i/t².
Use A(1)+A'(1)l+i A(1) q H/2. Its six-coordinate separated
representation follows by expanding H in source and receiver offsets.
Let M2=a(2-a)/b², M3=a(3-3a+a²)/b³,
M=M2+M3/q, phi=q a²/(2b). The bound is
3a²/b⁴+a²/b+(6a²/b⁵+1.5a²/b)/q
+M min(2,phi)+|A(1)|(phi²/2+q a³/(2b)).
This follows from Taylor remainders for t^-2,t^-3 and exp(i theta),
and the product defect; exact-real analysis, not outward-rounded f64.
The retained moments fold through the existing affine child map, with
the directional character evaluated at child frequency /3 and multiplied
by the placement phase. Signed source edits update the six coordinates
through existing ancestor incidence. Source L1 bound remains conservative.
Cache identity includes coordinate family. Existing query budget counts
summaries, not arithmetic; logical moment, summary-coordinate and
edge-coordinate counts are separately charged. Fixed six-slot row storage
is not a sixfold compression guarantee for rank-one-only scenes.

Independent model b857de0e, blob f566ac2ffcf5730afe376313a2e44d621c37b178:
48,600 kernel checks, 600 separated moment checks, 3,600 signed edit
coordinate checks, 600 child-fold coordinates, 60 complete observations
against dense quadrature with exact source coverage, and budget refusal.
All executed locally in Python/SymPy; the committed model blob matches
the executed local file. At half-widths 0.5,1,2,4,8 mm, wavelength 1 mm,
gap 10 m, offset (10,0) m and tolerance 0.001, rank-one pair counts are
1,43,259,4147,227059; adaptive pair counts 1,1,1,1,43.
At 8 mm logical retained moment coordinates 216 versus 186624 rank-one
rows. Model counts, not native timing, storage or GPU speed claims.
The first-admissible rank selector is not a calibrated optimal-cost selector.
Visual generator acb7c65c was executed and the output inspected.

Status: SourceBacked/conditional, not leafClosed. Four exact rational
polynomial identities written in the existing Agda owner; analytic
inequalities, machine roundoff, physical detector/visibility composition,
and native/kernel acceptance remain open. No CI, subagents, SLR changes,
or standards certification. Do not extend rank indefinitely before
measuring acquisition/reconstruction cost. Next integration: compose the
existing finite mirror-word/visibility and material operators with the
coherent and diffuse frontiers; retain coherence until detector power,
explicitly bound residuals and refuse unresolved coverage. Then integrate
edit-local coarsening and resident Vulkan with matched quality comparison.

Formal owner: [RTXCoherentTransportExact.agda](../../DASHI/Programmes/RTXCoherentTransportExact.agda).
Native companion: [dashiRTX PR #6](https://github.com/chboishabba/dashiRTX/pull/6).


## Spectral material response and retained directional chirp — 2026-12-09

Spectral transport is the underlying physical representation, RGB a terminal observer projection, not a material-state authority. Existing LightTransportFibreClosure already has material/spectral fibres and passivity, positivity, visibility and residual gates. Existing Fourier PR [#1576](https://github.com/chboishabba/dashi_agda/pull/1576) / [dashiCORE #5](https://github.com/chboishabba/dashiCORE/pull/5) own selected-output, conductor detail, mixed radix, chirp-Z and native lowering. Reuse them; no competing FFT backend. Existing MomentSource character cache is per query; a continuous off-grid frequency cannot be aliased to a cyclic index without an explicit error/coordinate rule.

Finite incoherent energy-bin operator: K=D+sum_l emission_l excitation_l^T+R, with nonnegative diagonal/factors and sparse signed correction R. Bin values represent integrated energy, not photon number or spectral density; angular/spatial measure must be accounted for before admission. Positivity checks only corrected negative entries; column sums of K no larger than common denominator guarantee passive total energy. Native operator_chart.rs c2603a66 checks these gates with checked integer arithmetic and returns an exact common-denominator numerator. Apply O(Nr+s) logical arithmetic, compile O(Nr+sr+s log s) upper bound, no dense matrix. Does not train a decoder or establish a physical measured material law. Coherent amplitudes remain in their separate carrier until square-law detection. A learned latent may propose coefficients but only physical residual/admission authorizes omission.

Retained chirp: previous rank-six model linearizes exp(i q H/2), which is insufficient at visible wavelengths even for small patches. With d=(receiver-source)/R, t=distance/R, l=u.d, H=d^T Q d, Q=I-uu^T, q=kR, |d|<=a<1/2, b=1-a, exact e=t-1-l=H/(t+1+l). Keep exp(i q H/2), approximate A(t)=1/(q t^3)-i/t^2 by A(1)+A'(1)l. Bound:
E=3a^2/b^4+a^2/b+(6a^2/b^5+1.5a^2/b)/q
 + (|A(1)|+|A'(1)|a) min(2,q a^3/(2b)).
Proof: same Taylor amplitude remainder and exact distance defect as existing directional chart, plus unit-modulus chirp and |exp(ix)-exp(iy)|<=min(2,|x-y|). Source/receiver chirps separate from bilinear Fourier character exp(-i q r^T Q s). The original carrier and linear amplitude must also be retained. At half-width 1 mm, offset (10,0) m, gap 10 m, wavelengths 700, 550, 400 nm, E=0.000508223, 0.000646785, 0.000889270 respectively; old rank-six sufficient bound 3.22533,5.22382,9.87524. At half-width 4 mm, chirp bound at 400 nm is 0.0570081 and refuses tolerance 0.001. Not an unconditional visible-light admission or native cost result. For a complete wavelength band use extrema of q and 1/q conservatively. Original graph used 1 mm wavelength.

Affine chirp child x=a+B v (scalar B=1/3): f'=B(f+2Qa), Q'=B^2 Q; placement phase f.a+a^TQa. Unlike pure character, child frequency depends on placement, so same grammar node/depth alone does not authorize cross-placement memoization. Full key includes local chirp, frequency, coefficient family, source revision and normalization. General bilinear Q can require nonuniform Fourier queries; admitted aligned grids can use existing selected transform or chirp-Z, else pay direct fallback. Prechirp construction, band selection, retained queries and edits must be charged.

Optical delay: at fixed coherence mode and wavelength-dependent amplitude treated as constant or separated basis, E(k)=sum_p a_p exp(i k L_p). Detector output is weighted sum of |E(k)|², equivalently a weighted path-pair sum by optical delay difference. Compute field FFT then power instead of enumerating all path pairs on an admitted uniform wavenumber/delay grid. Keep exact central carrier exp(i k0 L_p), quantize only detuning. For delay approximation L'_p, amplitude error <= |k-k0| sum_p |a_p| |L_p-L'_p|; power bound 2|Ehat| eps+eps². Dispersion, varying amplitudes, partially coherent mode mixtures and wavelength quadrature need separate bounds. Finite cyclic grid alias/units explicit, not all real delays periodic. Sparse/shared delay radix DFT recurrence F_N(k)=sum_{r=0}^2 exp(2pi i k r/N) F_{N/3,r}(k mod N/3). Cache by canonical coefficient node, length and suffix frequency on this grid. Dense coefficient construction is charged; sparse/dag upstream acquisition and runtime backend still open.

Formal sibling commits f63f54f0/3005dc32 (source atlas), ceecf74b/4d12701b/0be815ef (finite spectral control integral, scalar composition, coherent cross term, delay/chirp polynomial laws, early projection counterexample, GP fixed-weight update, factorized relight, nonlinear illumination/LOD counterexamples). These are finite source-written adapters and ring identities, not full formalization or reproduction of neural training, actual analytic/kernel acceptance or CIE calibration.
Model 95445c62: 4 initial symbolic identities, 1500 integer material comparisons to dense, 2 physical admission refusals, 1304 random selected Fourier outputs; repetitive 6561-bin fixture, 81 selected outputs, 60 unique DAG nodes, 298 memoized subqueries and 870 child edges versus 531441 direct terms (dense construction excluded from subquery count); 8100 detuning bounds, 100 detector pair identities/power bounds; additional symbolic chirp child law, 24300 chirp kernel/separation comparisons and 8100 child-phase comparisons. Independent Python/NumPy/SymPy local execution, no native or kernel receipt. No performance promotion; first-admissible higher rank may cost more, and arbitrary dense data may offer little sharing.
Status sourceBacked/conditional. Next P0: native chirp producer consumes existing Fourier selected plan, full physical spectral-coherent-diffuse composition with visibility and material changes, fit an actual reusable decoder to measured/procedural reference (held-out illumination, material, geometry), certify its residual, Vulkan acceptance and matched PBRT spectral / optimized RTX comparison. No new renderer owner, no SLR, CI, GPU or standards certification.

Owners: [RTXCoherentTransportExact.agda](../../DASHI/Programmes/RTXCoherentTransportExact.agda), [source atlas](../../DASHI/Physics/Optics/DashiRTXTransportRepresentationSourcesExact.agda), [LightTransportFibreClosure](../../DASHI/Physics/Closure/LightTransportFibreClosure.agda); native companion [#6](https://github.com/chboishabba/dashiRTX/pull/6). Chirp is model-only at this cut.


## 369 spectral observer and selected chirp integration — 2026-12-09

Retain original Hyperfabric query semantics and physical owner. Reopened master
NSCross369OrientationBridgeExact (literal complex-vector cyclic orientation),
NSTriadKN369HighHighGramBridgeReceipt (signed modal energy/helicity and
non-promotion of the separate Gram eigenvalue obligation), ns_transfer_capture_and_shell_schur_audit
(gross vs signed transfer and weighted Schur candidate), NS PR #1279. Reuse the
mathematical principle: retain signed amplitudes before quadratic observation,
use actual operator and residual norm, not a sign-profile surrogate. No NS
analytic/Clay result imported or claimed. Complex3 is not cyclic C3; tensor
characters are not automatically cyclic characters. Original Waleffe and
classical Fourier attribution retained.

Native chirp source 5b3d65bf / abc2d317 integrates a third chart into existing
DirectionalFrontier after rank-one and six-moment refusal. Retains full
quadratic phase with linear amplitude, uses three selected source moments.
At each child the exact affine phase transports f and Q; key includes
grammar identity, remaining depth, f and Q (all bits; singleton phase zero).
Where sum of absolute local quadratic coefficients fits allocated phase
allowance, use existing quadratic_character fold, dropping only local chirp
within allowance. Reserve half geometric slack for this approximation.
Endpoint queries may still be dense, or refuse their shared summary budget.
Geometry admission does not guarantee cheap acquisition. Retain current
source generation, update mass conservatively, reacquire deferred chirp
queries after edits. No persistent endpoint-query cache or GPU claim.
The independent fold model used 92–820 summaries on 27² physical fixtures;
model memoization and three-coordinate arithmetic differ from native
six-coordinate pure-character fallback; not a speed or native receipt.

Original dashiCORE #5 gains Selected64 in 44d56064: recursively evaluate
actual gather/stage predecessors, memo by stage and output index, preserve
inverse normalization, finite input and explicit state budget. Dense input
validation, plan roots/gather construction and map costs are charged. The
new local sibling integration crate (3a1d24ed, 3018670d, e5386117) consumes
this original stage plan for aligned optical delay and 2D chirp batches.
Main standalone RTX crate stays dependency-free. Delay carrier retained at
exact physical L, detuning grid has nonperiodic support guard, reverse FFT
index for positive optical phase, signed frequency and error envelope.
AlignedChirpPlane prephases 3 dense source moment arrays once; selected
x frequencies reused over rows, then selected y frequencies per x.
It uses the exact physical ChirpQuery of DirectionalWave, centered texel
phase correction, and refuses off-grid frequency defects exceeding model
tolerance. Dense prephase and source acquisition explicitly charged.
No arbitrary nonuniform FFT or transparent device dispatch; selection is CPU
reference. Native core and RTX compile gates remain open, no silent fallback.

SpectralObserver 93a088ea pulls nonnegative detector rows backward through
existing admitted D+UV^T+R energy-bin materials in reverse order. Numerator
exact with checked denominator products; no intermediate spectrum necessary.
For arbitrary finite frozen linear queries W, exact quotient x~y iff
W(x-y)=0; choose a basis of row span for rank(W) sufficient linear coordinates.
Any linear representation that factors every row must have rank at least
rank(W). This is representational minimality, not end-to-end work optimality.
Terminal nonlinear quantization only after physical integration. Uniform
floor code admission clips to [0,1] and tests monotone endpoints; use actual
display-transfer threshold preimages for calibrated sRGB/HDR. RGB8 alphabet
2^24, fixed-length ternary 16 trits (3^15<2^24<=3^16), Shannon 1948
source entropy depends on declared distribution and decoder side info; no
universal 24-bit physical-spectrum claim, no proof of optimum renderer.
Existing QueryIndexedProjectionAdequacyExact and ColourProjectionDiagnosticsExact
are reused in 62b94dbd, proving monotone same-code admission on Enclosed and
a concrete four-bin three-channel query collision separated by a filter.
CIE 1931 2-degree matching data source added, calibration not executed.
Real display gamut and nonlinear tone map must be specified.

459dde02 composes coherent contributions within identical (bin, mode), then
squares once, weights independent modes and adds diffuse energy before
pulled detector rows. 16402227 connects original RegionalObservation fields
and amplitude error to analytical power bounds:
(max(0,|Ehat|-eps))² <= |E|² <= (|Ehat|+eps)².
Sum amplitude errors within mode before power; sum independent mode/diffuse
energy envelopes after power. Floating result is not machine-certified
and cannot directly authorize exact integer code admission. Physical
mode identity, spectral/spatial quadrature, units, visibility, material
uncertainty remain explicit. No path-pair enumeration in runtime receiver.

Material fitting c0c27a7e uses meaningful convex coordinates of two admitted
physical response anchors, not arbitrary averages of neural codes. With
d=B-A, y=reference-A over training entries, D=sum d², C=sum dy,
choose t on integer weight grid [0,W] minimizing sum(t*d-W*y)²:
nearest integer to W*C/D, clipped, ties lower; D=0 chooses zero. Exact
checked arithmetic, sample cost including sparse correction scan, training
loss not a held-out bound. Convex response mixture retains positivity and
passivity and joins same reverse detector chain; geometric mixing semantics
must be admitted separately. Fit weight may be reused, its loss cannot be
transferred to different anchors. Actual procedural affine fit model tested
on held-out response/illumination; nonlinear family is a negative control.
Not a reproduction of GMS, NPRT, NeRFactor or either neural material paper.

Formal b982ac07: arbitrary finite rectangular rational matrix pullback
and same fixed-bin reverse chain, fixed solved GP posterior normal
equation, convex response dot linearity, exact least-squares square identity,
finite NCV probability*correction=residual expectation by induction,
compiled coherent path power via original compiledEqualsExpanded.
62b94dbd uses original Enclosed and QueryIndexedProjectionAdequacyExact.
Formal kernel acceptance outstanding; external network/GP covariance
optimization, GPLVM, measured BRDF latent training, neural importance
sampling and full analytic inequalities not reproduced or verified.
Sources registry 0915bf52 credits Shannon and CIE, prior neural sources
retained. No arbitrary latent average premise used as architecture.

Independent Python/NumPy/SymPy controls: 272632ec model blob
14ade33643143ee721d5c6996538837cd2921e8a matches local executed bytes:
1200 reverse detector channels, 10000 quantizer interval controls,
300 held-out affine material observations (maximum coefficient error
3.885780586188048e-16), 72 visible chirp observations incl source edits,
1 targeted small-curvature fallback, budget refusal, 100 Gram comparisons,
1500 exact grid minima versus exhaustive grid, 1500 convex/mixed detector
comparisons, 1500 regional coherent/diffuse detector enclosures; metamer
and nonlinear held-out negative controls passed. Some intervals cross
codes and are correctly not admitted. Model checks, not native execution.
14b8ca8a core model blob 7faf5a25e3677b9762377a84ba92dbfa5ed26e5e:
2048 selected stage outputs, 1700 delay bounds, 2160 aligned chirp
coordinates, budget refusal. Visualization 055581f2 blob
494d77dbbd037ddff3c6ea3e56051b6ae55fd31a generated and inspected.
Both model blobs and visual generator match committed bytes.

Remaining terminal P0: native/Agda/Lean compilation and source repair,
calibrated CIE and actual display code thresholds plus outward arithmetic;
full optical word/visibility and material boundary acquisition (including
refraction, polarization, multiple scattering); compose actual wave
coherence mode and spectral/diffuse source producers, not just receivers;
learn broader measured/procedural material response with certified residual
and original-paper training interfaces; cache/reopen/coarsen across
geometry/material revisions; original resident Vulkan and matched PBRT/RTX/
VkFFT quality, total runtime and memory benchmarks. SourceBacked/conditional,
not leafClosed. No CI, GPU, SLR changes, subagents, or standards certification.

Formal owners: [coherent](../../DASHI/Programmes/RTXCoherentTransportExact.agda),
[regional](../../DASHI/Programmes/RTXRegionalTransferExact.agda),
[query adequacy](../../DASHI/Core/QueryIndexedProjectionAdequacyExact.agda),
[NS orientation](../../DASHI/Physics/Closure/NSCross369OrientationBridgeExact.agda),
[NS Gram](../../DASHI/Physics/Closure/NSTriadKN369HighHighGramBridgeReceipt.agda),
[source atlas](../../DASHI/Physics/Optics/DashiRTXTransportRepresentationSourcesExact.agda).
Native [RTX #6](https://github.com/chboishabba/dashiRTX/pull/6) and [CORE #5](https://github.com/chboishabba/dashiCORE/pull/5).


## Exact terminal sRGB8 admission and finite coherent producer — 2026-12-09

The physical cut remains the existing 369/Hyperfabric regional support
owner. No new renderer. Fixed observer normalization and physical
revision are mandatory. Exact native integer admission 5efa4bd1 uses
all 255 transition preimages for clipped nearest-code sRGB8, ties up.
For transition t=(j+1/2)/255 the linear branch compares x*12.92 with
t; nonlinear branch compares x^5 with ((t+0.055)/1.055)^12.
Each table entry is the first Q40 grid integer satisfying that exact
comparison. The tiny rounded-standard knee discontinuity does not
change the nearest 8-bit code (10) on either side. The Q40 input
floor/ceiling uses checked multiplication or bounded long division,
and clipped endpoints share a code only if every value in the
enclosure has that code. The conservative grid may refuse an exact
rational lying within one grid unit of a transition. Refusal is not
an incorrect colour. Signed rational D65 XYZ to linear-sRGB matrix
is applied by choosing endpoints according to coefficient sign and
then clipping. This is a declared display transfer, not HDR,
adaptation, tone mapping, ICC calibration or CIE spectral quadrature.

5efa4bd1 adds exact complex rectangles and energy intervals on
declared common integer units. Sum each coherent (bin,mode) group
before squaring; minimum square is zero for an interval containing
zero, else minimum endpoint square. Independent modes add energies
with declared nonnegative weights. All integer products/sums refuse
overflow. aac4779a consumes existing wave_chart pulled amplitude
rows and certified source L1 residuals, then the exact spectral
observer; counts coefficient visits. Geometry/weight/phase and
physical source uncertainty must already be bounded by the producer.
No claim of certification for floating chirp/FFT input or arbitrary
partially coherent scene. 023b1357 attaches the same code admission
to actual existing Q40 diffuse JointResident publication and
refinement. A declared white normalization maps the original linear
RGB radiance units to display-linear one. Existing same-revision
envelopes intersect; conflicts refuse. Colour policy may refine when
the original radiometric queue is empty, and skips already resolved
receiver subtrees. It snapshots admission once per call, so newly
resolved leaves may incur additional acquisition before next round.
No measured speedup or global work optimum.

Formal 14968d80 extends the original RTXRegionalTransferExact
Enclosed owner with threshold counting monotonicity, subinterval
code preservation including same-observation meet, nonnegative
square, weighted independent-mode and diffuse energy enclosures.
Absolute-coordinate bound extraction from signed rectangles, exact
sRGB cut-table correspondence, native compiler and Agda kernel
acceptance remain separate. No new postulates or competing interval
owner.

Independent exact-rational model 995c31ec: 765 threshold endpoint/
crossing checks, 4000 rational interval checks (3762 admitted),
12000 signed XYZ corner/channel checks, 2500 coherent rectangle
and explicit pair-power identities, 1500 weighted detector
enclosures. All passed locally; committed model blob
1cd60087d9ff765db92b0c65f651ab583fb3c68b matches executed bytes.
Table independently regenerated with matching length, sum and
index-weighted sum. One Q40 unit spanning the 100/101 threshold
refuses, whereas normalized interval [1,5] admits saturated code
255. SVG 976a4b48 was rendered and inspected; exact source SVG
blob 18acbc1fba737c90979d4567fd7577cba8d957b5 matches committed
bytes. No native/Agda/Lean/GPU compilation or execution.

Remaining P0: exact signed physical field and spectral source
calibration (CIE 1 nm data and energy measure), machine-enclosed
chirp/FFT and transcendental weights, persistent colour-query
admission summaries and coarsening/revision-local envelope reuse,
physical material/refraction/polarization/multiple-scattering
acquisition and certified learned operator residuals, resident
Vulkan and matched PBRT/RTX quality/time/memory comparison.
Retain the original paper owners and their full learning obligations;
do not promote finite inference proofs to full neural training.

Owners: [regional transfer](../../DASHI/Programmes/RTXRegionalTransferExact.agda), [coherent transport](../../DASHI/Programmes/RTXCoherentTransportExact.agda), [source atlas](../../DASHI/Physics/Optics/DashiRTXTransportRepresentationSourcesExact.agda), [native RTX #6](https://github.com/chboishabba/dashiRTX/pull/6).


## Bounded Fourier, directional geometry and calibrated CIE observer — 2026-12-09

This continues the original 369/Hyperfabric physical cut; no new
renderer or Fourier stage topology. Previous round numerical source
commits: CORE 34cca0c2 shares its selected predecessor traversal between
floating and bounded carriers; 0cde55f9 adds checked outward Q40 complex
rectangles, exact quadrant reduction and bounded Taylor roots with lazy
plan-owned root reuse. Machin rational pi window
[3454217652357,3454217652358]/2^40; degree-21 Taylor remainder on
[0,pi/2] at most 2^22/22! < 2^-40. No libm accuracy premise.
RTX 4d89bc34 consumes the bounded plan for integer optical delay ticks:
retain exact carrier turns, quantize detuning delays, enclose the
phase defect with 2*pi*|delta f|*sum L1(a)*|L-Lgrid|. Convert its
complex rectangles to the existing spectral observer on Q80 energy
units. No arbitrary real-delay or continuum quadrature claim.
Independent 450758e2 model blob 9755f1e1cbd6d8a43468f027f8a9ade9aab7ae2e:
2120 root, 719 selected mixed-radix, 540 optical-delay comparisons
against 80-digit oracle; exact cancellation, inverse normalization
and budget refusal. Widest tested root coordinate interval 19 Q40
units. Exact rational Machin and Taylor constants independently checked.
dd7ff329 adds CIE decimal parser, nonnegative row pullback and cell
hulls; regrid rational energy without clipping, avoiding intermediate
Q80 denominators in the XYZ conversion. 4e42d34e independent synthetic
grid model blob 4b4d3bb0a0a92b4d0d1f45fe9491ee92eec9d0ae: 5000
unclipped regrids, 9000 cell samples, 600 observer enclosures, incorrect
checksum refusal. Both earlier models rerun locally.

Current round CORE 6e6db0fe extends the same interval carrier with
rational quotient, square, integer sqrt, upper norm and phase turns.
An interval of turns wider than a full turn conservatively returns the
unit coordinate square; otherwise reduce the lower endpoint exactly
and widen by 2*pi*interval width. Checked overflow refuses. Root cache
is immutable mathematical data; source/query memo is per execution.
An unsuccessful query can still have generated reusable roots; no
transactional budget or timing guarantee across calls.

RTX dd44edc5 / 83f06ac0 exposes the bounded counterpart of existing
DirectionalWave retained chirp in the existing CORE integration crate.
Length units and cycles per length are explicit Q40 enclosures, not
promoted floating estimates. Enclose R, normalized source/receiver
coordinates, direction, curvature, carrier, scale and the original
Rayleigh–Sommerfeld sufficient kernel error; refuse geometry outside
a<1/2 or kernel tolerance. Preserve complete quadratic phase and three
linear-amplitude moments. Aligned frequency differences of m/2 turns
on centered texels reuse the original selected mixed-radix stages
with shared centered-grid phase; a bounded frequency residual adds
explicit phase error. Off-grid requests have a charged dense direct
fold with separate term budget. Initial three dense moment arrays and
source phase construction are paid. The bounded counterpart is not yet
the sparse MomentSource grammar frontier or a GPU dispatcher.
No implicit certification of f64 DirectionalWave results.
18bb50e5 model blob 727ed509f68f832fc66fe3ed43fb1b2039a9ba77 matches
locally executed source. 96 comparisons of enclosed directional output
with 80-digit original scalar RS quadrature, at 400/550/700 nm and
1/0.5 mm half-width, 10 m offset and 10 m gap. Q40 sufficient normalized
kernel bounds respectively at 1 mm: .0009098809041461209,
.0006617752360398299, .0005200005680308095; at .5 mm:
.00020213956941006472, .00014702151202072855, .0001155254785771831.
All six below .001. Model exercises center-aligned selected
transform and direct off-grid fold; does not exercise every nonzero
aligned bin in the new native adapter or native overflow guards.
SVG 886b58e8 rendered and inspected; source blob
bfc352be0b79a74aa1c958edb4c6c375ab3adf45 matches committed bytes.

Formal 99716a84 extends RTXCoherentTransportExact, using the existing
BishopMachinCrossEnvelopeBishopOrderExact original Machin real and
all-stage 4/25^n bound, n=16, not another pi definition. Midpoint
6908435304715/2^41 and radius 1/2^41: exact rational finite slack
and absolute-value triangle give the native Q40 closed ball.
Concrete scaled Taylor remainder integer comparison and centered
character numerator identity added. Source-written; kernel replay,
original trig-period semantic weld and ordered interval/analytic
stage correctness still separate.

Official CIE data acquisition closed at byte-identity scope.
e5262117 vendors unchanged 471-row 360..830 nm 1 nm table via
public colortool mirror, official SHA-256
fa663e3535a7e0763a745993a1f0a192eb0275ac46ad2d1befd7626841e713c1;
committed Git blob 9b4e3f73b4bb412a762a6d03cb8060bfea652a6e
matches mirror. 4f003dc2/5b7b38f8 attribution CC BY-SA 4.0,
original DOI and byte-preserving CRLF git attribute. 1baab3af
exposes bundled CIE data and native regression source for original
metadata sample 479 nm. 835c2cae independent exact BigInt model
executed on committed table: 960 XYZ enclosures, 11520 cell sample
checks, 960 signed RGB/display checks (493 channel admissions);
same model function retained with local Node checksum wrapper.
The data is nominal observer calibration, not monitor or full scene
calibration. Physical source energy units, quadrature and D65 white
normalization/adaptation are not inferred by the model.

Remaining P0: original sparse regional frontier integration of
bounded chirp, persistent colour admission summaries, local revision
reopening and coarsening; bounded source/material/refraction/
polarization/multiple scattering acquisition; exact spectral measure
and white normalization; broader learned response fit with certified
residual and original-paper obligations; native Rust/Agda/Lean
compile and proof repair, resident Vulkan and matched PBRT/RTX
quality/time/memory comparison. No native, kernel, CI or GPU
execution; no claim of end-to-end renderer or work optimality.

Formal owners: [coherent transport](../../DASHI/Programmes/RTXCoherentTransportExact.agda), [original Machin rate](../../DASHI/Analysis/BishopMachinCrossEnvelopeBishopOrderExact.agda), [regional transfer](../../DASHI/Programmes/RTXRegionalTransferExact.agda); native RTX [#6](https://github.com/chboishabba/dashiRTX/pull/6), CORE [#5](https://github.com/chboishabba/dashiCORE/pull/5).


## Bounded sparse source reuse and Paper 9 donor audit — 2026-12-09

Reopened the current Paper 9 manuscript and original PR #1546
(research/pi-p0-consolidated-gmp-master-20261123), not only the older
Machin roadmap. Its December 3 entry identifies the intended source
terminal CM163BishopHecke41OriginalGlobalAcceptanceExact with original
period, sameReal and allRaw/allExpanded; kernel acceptance remains open.
Paper9StablePrefixTreeExact (blob 0f345684), Paper9IndependentReplayReuseExact
(66befdcb), and Paper9FiniteEndpointAdmissionExact (a9be9559) expose
same-leaf reassociation, same decoded key/checked plan uniqueness, and
strict endpoint bucket checks. Reuse the principle of fixed literal
source identity and sufficient terminal observation. These are donor
patterns, not imported claims that interval arithmetic is associative or
that the π byte parser certifies RTX. The Q40 Machin enclosure remains
adequate; no arbitrary-precision π runtime dependency added. Chudnovsky
same-real and NTT/CRT backend acceptance are independent Paper 9 gates.
The historical binary-split and power-two/C3 negative controls remain:
no external fastest-π claim and no automatic ternary speedup.

06be11ee exposes read-only immutable node identity and source cover
from existing MomentSource and DirectionalFrontier. 6971e35c adds
BoundedSparseFrontier to the existing CORE integration owner, not a new
source tree. The original floating partition proposes a complete source
cover; bounded chart re-evaluation at the original physical world
endpoint uses exact-binary64 input semantics, Q40 boxes and refuses
rather than trusting floating moments or floating error. Source leaf
values enclose the actual represented binary64 numbers; external
physical calibration errors remain separate. Geometry fixed for this
wrapper. Source edits use original copy-on-write; old node indices
remain immutable and cache private to one owner. Memo key contains node,
height, both linear and all three quadratic interval endpoints; h=0
canonicalizes all phases. Retention has a capacity cap; missed or
unretained summaries count against explicit acquisition budget. Small
quadratic phase in turns is removed only with an explicit error
2*pi*sum(abs(q))*source L1 mass on all three normalized moments. Exact
affine translation restricts linear frequency and quadratic phase to
each 1/3 child; no fine source materialization in the bounded fold.
Construction of the existing floating cut still costs work, and
bounded chart failure has no adaptive bounded split fallback yet.

93b1e0d4 avoids rounding wavelength before reciprocal. For positive
normal binary64 wavelength m*2^e, enclose the exact reciprocal directly
on Q40 using integer numerator/denominator. For represented 400 nm,
prior reciprocal interval width 6250004294827 Q40 units (~5.684 cycles/m),
new width one Q40 unit (~9.09e-13 cycles/m). This is a representation
improvement, not a claim about physical wavelength uncertainty.

9f69aeb4 independent executed model blob
2672389cc6d35336562ede4178468abffad544db matches local Git blob:
84 sparse moment comparisons with 65-digit reference, 45 nonzero
aligned/negative/aliased Fourier moment checks, five exact reciprocal
checks, repeated-query zero new summaries, budget refusal and identical
cold rebuild bounds. In 81x81 repeated grammar fixture, cold build
1550 summaries; three separate placed edits each six new summaries
and 32 cache hits, fresh rebuild 1551/1552/1553. Counts exclude chart
setup, support traversal, source edit, memory and lookup cost; no
speedup claim. This tests the sparse moment fold and centered transform
model, not a full native bounded frontier replay. SVG 21c1092a rendered
and inspected, source blob 7007ecc279626bb59a043d014da4e738e647e024
matches committed bytes.

fd26f24b retains a complete colour admission stamp in the existing
JointResident (source revision, geometry revision, white normalization).
A matching stamp returns already admitted with zero receiver snapshot
traversal and zero new pair tests; any committed split invalidates it.
Changed physical revision or display normalization cannot match.
Native regression source covers repeat and changed normalization and
geometry. Full patch publication remains proportional to output
patches, partial-region incremental admission and cross-edit envelope
transport remain open. c35fd8b4 extends original Agda coherent owner
with arbitrary-scale affine phase polynomial identity and first-moment
translation via rational ring solver. No kernel run, no interval
reassociation asserted.

Next P0: bounded producer construction and adaptive splitting without
pre-acquiring float charts; persistent endpoint/region admission
incremental update, revision-local receiver envelope transport and
coarsening; physical source normalization, material uncertainty,
refraction, polarization and multiple scattering, certified learned
residuals; native compilation, pinned kernel, resident Vulkan and
matched PBRT/RTX quality/runtime/memory. No CI, GPU, SLR or subagents.

Formal owner: [coherent transport](../../DASHI/Programmes/RTXCoherentTransportExact.agda). Paper 9 [#1546](https://github.com/chboishabba/dashi_agda/pull/1546), native RTX [#6](https://github.com/chboishabba/dashiRTX/pull/6).


## Bounded endpoint acquisition, persistence and material residual — 2026-12-09

Native RTX research/dashirtx-geometric-frontier-20261208:
febae6ff removes floating directional chart/cut acquisition from the
bounded endpoint consumer and splits refused source cells into all
nine original children. Terminal center samples use zero chart extent
and retain their original quadrature area. f7ab6dfd adds grammar-only
construction and copy-on-write editing without eager floating moments.
624ae88b retains one fixed endpoint's bounded support and opens only
the unique affected row after a placed edit. Multiple edits union
dirty rows; checked signed sum endpoint replacement is staged before
publication. Repeat endpoint requires no new chart, address or moment
acquisition. Existing replaceExact is the nonnegative donor;
RetainedSignedEndpoints extends that identity to signed wave
coordinates in the original coherent owner.

2d720069 certifies the existing passive decoded spectral mixture
against complete finite reference intervals in the original bins.
Column L1 residual includes all unseen/off-diagonal entries, with
upper column passivity and explicit dense reference acquisition.
MaterialColumnResidual adds the finite nonnegative detector
majorant to the regional owner using the existing sum pattern.
Actual signed absolute triangle, exact reference generation,
continuous material calibration and machine correspondence remain
separate. No new material latent or spectral semantics.

Native independent model 1e653a5d (blob
19565bf82d11f74fbba9844ab15ee7e2bdaf6d79): 48 mixed-depth complete
cuts, 960 local sum replacements, 960 staged-publication invariance
checks, 80,000 exhaustive two-bin passive detector residual checks.
No native or Agda execution in this environment. Remaining P0:
bounded receiver-region producer/admission and coarsening, revision
local geometry/envelope preservation, calibrated material/refraction/
polarization/visibility/multiple scattering, native + pinned kernel
acceptance, resident Vulkan and matched PBRT/RTX comparison.


### Restricted coherent dielectric interface

Native d2f6084b adds Q40 Snell/Fresnel s/p interface coefficients,
power-normalized propagation, signed reflection and complex TIR
phase. No branch is selected from unresolved critical-angle input.
DielectricFluxIdentities supplies the exact rational numerator
identities for flux conservation and unit TIR power in the existing
coherent owner, with Maxwell boundary, basis and normalization
premises explicitly separate. Independent local model e8d3183a
(blob f9cc21081bca7611b4475366bf9fdfcc5eed26ec) exercised 2,000
index/cosine fixtures (1,280 propagating, 717 TIR, 3 critical refusals),
19,970 scalar bounds against 75-digit Decimal and a wide critical
refusal. No native or kernel execution. Actual global geometry and
basis rotation, wavelength-dependent calibrated index acquisition,
absorption/roughness and multiple interactions remain P0.


## Bounded Jones and coherent return seam — 2026-12-09

Native specialist f8ef8ec5 adds ordered 2x2 Q40 Jones composition,
phase-turn basis rotations, separate orthogonal detector coordinates,
and a fixed strict-contracting coherent return operator. The existing
RTXCoherentTransportExact owner now has JonesFrameExact rational
rotation power and inverse-coordinate identities, the existing DielectricFluxIdentities already owns TIR normalization;
and CoherentReturnExact.nextReturn on the original
DiscreteWave/Linear carrier: partial + next = b + K(partial).
The finite recurrence is not an infinite-series convergence proof.
Physical frame geometry, norm/tail semantics for interval arithmetic,
strict contraction acquisition, general scattering and local kernel
acceptance remain open. No CI or kernel execution.


## Receiver-box producer and coarsening — 2026-12-09

Native 040b10c6 extends the original bounded source grammar to uniform
pointwise Q40 receiver boxes; 68d32bc1 retains multiple demand cuts with
source-row inverse incidence and total row cap; 156b9c9e acquires a
complete receiver partition, explicitly retains unresolved leaves and
coarsens equal admitted child observations. Existing PointwiseCut
source-add/receiver-select semantics remain unchanged.
ReceiverObservationCoarsening in the original regional owner proves
that a common pointwise observation on a covered pair of child domains
is also valid on the parent; closedSplit establishes the finite
integer axis cover. Native midpoint, signed coordinate correspondence,
sound classifier production, persistent revision-local admission tree,
physical geometry edit and kernel acceptance are separate gates.


## Compressed geometric words and secondary-source solves — 2026-12-09

Native dade3c34 discovers a finite parallel-mirror corridor word without
enumerating reflections, with rational endpoint, parity, squared
length and affine aperture support. b3240b58 transports one homogeneous
path phase and solves a restricted passive two-patch secondary-source
state and its signed residual on edit. Original coherent owner gains
CompressedMirrorAffine, DirectReturnNumerators and RepeatedFibreExact.
These are exact ring and finite composition identities, not the full
Euclidean quotient/aperture proof, complex interval enclosure proof
or infinite norm convergence. Preserve the original dielectric,
coherent and regional owners. Kernel acceptance, general geometry and
physical phase/frame/energy normalization remain separate.


### Persistent passive graph, phase sections and actual observation loop

Native specialist 2a06d17d includes sealed compressed MirrorRun,
direct Jones solve and phase, PassivePairResident signed corrections,
PassiveNetwork fixed-support SCC-local direct solve (size <=2),
bounded uniform Lambertian Region-to-energy coupling and diffuse Q80
regrid, common-frame phase alignment and same-field intersection,
actual SpectralReceiver CIE/sRGB acquisition, per-source revision
retention and source-wide RS absolute-mass priors. The regional owner
adds CoarseFieldMajorant nonnegative square/cube denominator
monotonicity and two-component power bound plus SourceLocalReuse
predicate transport. These are exact finite seams, not analytic RS,
physical radiometry, general SCC correctness or machine interval
certification. Existing meetSame and receiver cover proofs retained.

Two independent executed Fraction models are pinned in native
2a06d17d: compressed geometry 1,944 traversal comparisons, 500
power/500 direct solve/500 residual checks; passive graph 18,850
reachability checks, 1,280 exact cold equalities over 80 initial
networks and 1,200 edits, 1,746 vs 7,200 component solves, 2,000
RS magnitude and 500 revision checks. Not native or kernel execution.
Remaining physical and acceptance gates recorded in native roadmap.


## Virtualized pointwise surface response — 2026-12-09

Native f1397d9b uses the original Region pointwise integral bounds
to enclose nonuniform diffuse surface density by positive lower/upper
comparison systems on a complete two-plane leaf partition. Positive
interval Schur substitution admits up to 64 states with strict upper
row contraction and checked pivots. Refinement intersects same-scene
parent enclosures, material edits preserve geometry only, blocker
edits invalidate old/new footprints. 46fdafea adds local point equation
probes and actual CIE spectral admission before section splits.
Regional SurfaceComparison extends Enclosed with positive product,
probe, same-value meet and finite pointwise comparison induction.
Coherent PositiveSchurExact supplies cleared denominator identity.
The full real integral comparison, convergence, outward fixed point
correspondence, general geometry, physical calibration and kernel
execution remain unpaid. Independent finite rational/Q40 model
aa02671d reports 120 physical quadrature fixtures including 58
nonuniform, 960 coarse and 1,920 fine inclusions, 1,440 parent meets,
960 point probes and 1,353 Schur-coordinate inclusions. It is not
native i128 execution or a continuum experiment.


## Retained coarse operator and deferred fine physical equations

Native 97550725 retains a positive interval inverse, deletes a
selected principal coordinate and borders two children. Successful
updates reuse the unchanged coefficient block and have quadratic
product count; dependency inflation can cause a counted cold
fallback. 81cf32a7 adds same-scene local equation meets without
materializing a fine inverse, up to 4096 leaves. The actual colour
consumer chooses local splits. fd7c7221 adds the analytic full-plane
unit-kernel-mass majorant and signed revision transport on deferred
cuts. The strict reflectance bound provides the new contraction;
old/new blocker footprints select direct defect rows. Old fields
widen by the certified physical difference radius before meeting
the new prior. This is restricted parallel diffuse geometry.
RetainedSchurExact supplies cleared-denominator entry identities;
DeferredSurfaceRows reuses same-witness meets and complete child
cover inheritance. Full matrix summation, analytic full-plane
integral and fixed-point norm convergence, native enclosure
correspondence and kernel execution remain separate. Independent
exact/Q40 testing is recorded in the native roadmap.


### Complete hierarchical source interaction cuts and prior art

Native b4f382b9 retains source-tree hulls and uses a complete
best-first source cut for each requested physical row. Root-first
actual CIE acquisition doubles the bounded node budget only on
unresolved observations, and local virtual splits evaluate two
receiver rows without opening every source leaf. 42c1dd3b pins
independent exact finite testing: 696 queries, 4518 cut replacement
checks, 6241 vs 8783 full-tree node visits, 58 root-only stops.
Regional HierarchicalSourceCut proves the pointwise hull and
same-witness partition-meet seams. Coherent PlaneMassNumerator
records the finite-disc cleared numerator, not the analytic
integral or limit theorem.

Prior art: Hanrahan, Salzman, Aupperle, A Rapid Hierarchical
Radiosity Algorithm (SIGGRAPH 1991), https://graphics.stanford.edu/papers/rad/ ;
Lischinski, Smits, Greenberg, Bounds and Error Estimates for
Radiosity (SIGGRAPH 1994), https://doi.org/10.1145/192161.192176 .
Hierarchical form factors and conservative exact radiosity
enclosures are established prior art, not novelty claims. The
DASHI-specific target is the retained indexed geometry, same-scene
and revision-local receipts, actual spectral consumer admission,
and eventual unified coherent and diffuse Vulkan implementation.


## Persistent active interaction partitions and oriented mixed observation

Native e01c4ef3 retains complete active source contributions, exact
endpoint totals, same-revision best meets, split priority and dependency
snapshots. Stable probes replay no old terms; changed hulls/topology
are checked on the active cut, old/new blocker footprints mark dirty
terms. Dirty refresh beyond the budget restarts at a certified root.
The original retained source cut and same-revision meet owners are
reused by RetainedActiveSourceCut. No old best meet across physical
revision. Active checks and blocker marking still scan retained
terms; no inverse incidence claim.

Native 0e7eddeabb adds separated oriented integer orthogonal
rectangle charts, nonparallel positive cosine kernel enclosures,
conservative opaque axis-aligned blocker projections, and geometry
derived incident/reflected/transmitted s/p frames for the original
Fresnel/Jones owner. OrientedRayExact supplies rational vector
normal/length expansion and reciprocity numerator seams and keeps
the existing Optics.SnellRefractionReceipt as physical law owner.
Neither exact vector normalization, analytic hemispherical bound,
full scene visibility nor native interval correspondence is proved
by these numerator identities.

Native de9e1dc3 integrates actual diffuse surface acquisition,
coherent sparse-field acquisition and optional fixed coherent
endpoints in the original spectral point observer, with explicit
common Q80 energy units and same-mode amplitude grouping.
MixedEnergyRegrid and MixedCoherentEnergyExact retain the existing
finite positive energy and coherent cross-term algebra. No automatic
geometry/frame/phase registration, physical calibration or full
coupled diffuse/specular solve. Source-written proofs, not kernel
accepted. See native roadmap for exact finite model executions.


## Persistent oriented source forest and common observation

Native 17287b9b adds the complete many-surface row forest with stable
nodes, same-scene local field meets, strict combined row upper mass
after reflectance, and explicit source partitions. Individual planar
mass <=1 does NOT imply a unit scene bound; overlapping angular
supports require a combined certificate. OrientedSceneForest in
RTXRegionalTransferExact provides finite product/sum, same-witness
row meet, combined mass upper and exact endpoint replacement seams.
The real norm/continuum/visibility correspondence is not proved by
these numerator-level enclosures.

Native 6dcdf698, 60aa3e64, b7243edc, 82b19850 integrate bounded fair
row sweeps, normalized exact hitscan, shared calibrated energy
regrid and the original mixed observer. 2f53b193 and de6d691b add
generation-safe material cuts and selective opaque blocker revision
reopening; the field prior is reset rather than transported by a
signed difference radius. Pending dirty terms cannot admit stale
totals. Existing RetainedActiveSourceCut.retainBest/reuseTerm and
DeferredSurfaceRows.inheritCover are the algebraic owners; actual
geometry dirtiness completeness and native implementation acceptance
remain distinct. Exact finite revision reference c0dd0df4 reports
207106 field inclusions over 5000 operations, 200 emission and
200 visibility-matrix revisions; exact rational reference, not native
or analytic qualification.

Remaining: combined first-hit mass/weighted contraction, scalable
interaction incidence and observer-directed scheduling, general scene
visibility and geometric path/frame closure, rough/angular scattering,
coupled coherent/diffuse transport, measured radiometry, native and
Agda kernel acceptance, resident Vulkan. See native roadmap for caps
and exact execution evidence. No CI or GPU execution.


## Weighted scene comparison and signed physical revisions

Native 5d857855 retains a positive diagonal weighting certificate
for the complete upper interaction matrix, checks A w <= q w,
q<1 in Q40 and produces per-surface priors. w=1 is the fast path;
bounded positive Neumann candidates are explicitly checked.
RTXRegionalTransferExact.WeightedSceneComparison (dea687f9)
proves the finite weighted row bound and the same-new-witness
transported meet. RetainedSchurExact.physicalRevision already
supplies the signed algebra. The native revision uses the old
field to bound d = delta E + delta T X, then the new certificate
to enclose the signed resolvent response. Blocker insertion/removal
sign uses positive transport and monotone opaque visibility;
replacement retains both signs. No unproved real convergence,
signed translation or machine correspondence is inferred from
the finite natural-number induction.

Native 340d4fff, d9e00fef, 6f89dd3a, 53b4a37c route bounded
four-hop normalized upstream influence into the existing mixed
point observer, sharing the existing term and split budgets.
The checked weighted contraction and complete source cut remain
the certificates, not the ordering heuristic. Independent exact
Q40/Fraction reference 954c4e72: 100 finite nonnormal scenes,
1200 revisions, 32832 inclusions; 100 weighted initial admissions,
300 positive, 300 negative and 300 zero-revision sign controls,
300 finite visibility coefficient changes. No native i128,
scheduler performance, geometric or continuum qualification.

Open analytic and engineering obligations: stronger joint first-hit
or weighted spatial certificate; scalable inverse incidence and
quantified scheduling progress; general visibility/path/frame
closure; rough/angular and coupled coherent/diffuse scene equations;
calibration, native/Agda kernel and resident Vulkan acceptance.
Source-written proofs remain unexecuted. Classical positive
matrix scaling, Neumann series and perturbation theory attribution
retained in native PRIOR_ART.md. No CI or GPU execution.


## Closed opaque first-hit angular ownership and visual demo

Native f08ecfdc adds explicit closed opaque oriented scene mode:
all other declared surfaces are two-sided occluders of open legs,
back-facing surfaces absorb. Joint weighted mass <= max source
weight, after reflectance, can intersect the complete pair row
upper bound. eb45f76d and d4d0fac8 add retained five-face outward
hemisphere cuts, cosine Jacobian z/(pi |d|^4), conservative nearest
opaque-hit labels, unresolved common mass cap, camera query and
domain field hull. FirstHitAngularCover (ecf6dc9a) proves finite
exclusive labels, eligible support <= complete support and positive
joint field cap, not analytic solid-angle integration, null seams,
complete geometric first-hit or machine correctness. Material edits
retain angular cells; blocker edits currently clear them while
pair cuts still reopen selectively. Native and kernel unexecuted.
Independent exact rational model 6ff7dfe7: 20 scenes, 6400 cells,
7011 resolved exact ray checks, 19200 Jacobian checks, 20 unit mass
enclosures; axis-aligned sampled control, not native or continuum.

Demo-first gates in native roadmap: local build/Agda verification;
first actual native CPU spectral image; nontrivial admitted surface
coverage and explicit unresolved status; retained camera/tile
presentation; resident Vulkan on target; then general path/frame
closure, rough and coupled coherent/diffuse. Native integration
oriented_visual_demo.rs (89884f15, 9802623d) is source-written with
coarse/refined/moved-warm/moved-cold and actual CIE code comparisons.
Independent actual NumPy visual target 08a35f77 / 25e43893 (720
quadrature sites, 96x64, 2696 changed pixels) is a sampled floating
reference, not native/continuum acceptance. No native frame output,
CI or GPU qualification claimed.


## Demo complexity acceptance (2026-12-10)

Keep the original computational-optimality target at fixed observer
fidelity, with explicit full output Omega(n), setup amortization,
discovery/retained state and revision costs. Native 2d11f74c uses
the existing RetainedActiveSourceCut endpoint replacement seam for
angular contributions, under a frozen same-probe physical source
witness; no new exactness theorem for geometry is inferred.
Independent integer model b8844673: 81600 exact assertions, at 1024
splits 10598500 vs 41060 term evaluations over 20 fixtures. Queue,
domain, geometry, memory and runtime excluded from that ratio.
Native 50683171/8f775b46/e47d7778 add named work receipts.
93e436a8/f3eb1e7f/83cca24f add separate camera cache, regional
bundle-to-common-CIE-code with complete binary pixel cover, and
independent image/depth/angular budgets. Reuse original observer
same-value meet and FirstHitAngularCover; a bundle's geometry and
physical domain correspondence remain premises, not kernel accepted.
Worst-case binary tile traversal 2n-1 nodes, dense output still n.
No native timing or asymptotic sublinear theorem. Persistent
inverse incidence, shared spectral geometry, regional retention
and matched-fidelity Vulkan remain P0. Formal/continuum and native
qualification still open; no CI.


## Reverse incidence and retained camera cover

Native d1c46bb9/fb3adc41/3fff3047 maintain reverse source-to-active-
receiver links, stage parent/child replacement, notify changed
source/ancestor hulls and skip stable same-generation rows.
Reuse RetainedActiveSourceCut and same-witness meet; reverse
completeness, native scheduler and machine correspondence remain
unaccepted. Changed rows still clone/scan; revisions globally
seed retained rows. Native df25dc62/314febce/223e888a retain a
binary camera cover, reuse same-witness admitted codes and exclude
subtrees with both old/new blocker misses. Actual geometric
negative-certificate soundness and complete camera cover lowering
remain analytic/native obligations. Colour invalidates by physical
generation; no general receipt-owner proof or sparse presentation.
Independent integer incidence/1D support model 527a8033 executed
2056100 assertions; 2048000 flat row checks vs 126500 notifications,
409600 flat leaf tests vs 17528 hierarchy guard visits. Not native
or continuum evidence. No new Agda theorem claimed. D0-D2 local
native and kernel acceptance remain open, followed by physical
inverse blocker/field-to-tile incidence, patch presentation and
matched-quality resident Vulkan. No CI or GPU execution.


## Controlling bidirectional optics and delta-rendering phase (2026-12-10)

Crosswalk to native RTX roadmap 89ba0e95. User-origin camera/world
bidirectional acquisition and bokeh demonstration, with original
delta-rendering intent retained. No new theorem or kernel acceptance
in this documentation update. Existing restricted D0 native build and
D1 actual pinhole CPU frame stay immediate; D2a shared primary
screen/world frontier and chart registration, D2b recursive
observer-conditioned transport, D2c finite-aperture geometric bokeh,
D3 resident optical delta patches, D4 actual Vulkan qualification,
D5 expanded material/wave optics including pupil/straightedge
diffraction. D2/D3 can overlap after D1.

Reuse ObserverConditionedMultiscaleTransport, RecursiveRadixHypervoxel,
CoarseFineRelativeFibreExact, CoarseDynamicsCommutatorExact,
ConsumerRelativeReductionKernelExact, LocalFibreHyperfabricExact,
IndexedCubeHyperfibreExact and LightTransportFibreClosure. Distinguish
pullback of endpoint demand, forward physical contribution, overlap
gluing, and residual reopening. A camera frustum culls primary
candidates only, not offscreen illumination. Endpoint aperture/pixel/
time/spectral measure, path order, chart and coherence must survive
coarse/fine transport. A tile mean does not certify every pixel.

Fixed positive physical X=E+TX, linear pre-CIE observation P, Z=P+ZT,
r=E+T Xhat-Xhat imply endpoint error Zr; weighted contraction with
Aw<=qw, q<1 for sound nonnegative upper matrix gives normalized
Neumann tail <= (Pw)*q^(m+1)/(1-q)*max_i |r_i|/w_i for positive P.
Native first-hit clipped joint row cap is not itself that entrywise
matrix certificate. Prove/admit operator and measure correspondence
before using this to replace heuristic influence. Preserve signed
residuals and complex amplitude-before-power semantics. Coarse/fine
defect Q_r T_f - T_c Q_s remains a witnessed error, not universal
commutation. For common physical chart, revision identities
(I-T_new) delta X = delta E + delta T X_old and
delta Y = P_new delta X + delta P X_old separate camera/observer edits
from scene dynamics. Bind owner, parent, sequence, chart and revision;
old/new support and disocclusion remain explicit. Same-scene
admission persists; different revisions need transported witnesses.

Optical donor audit on master:
GeometricalOpticsRefractionLensPrismExact (blob
d6478e8a577070f77d9f535440ff9b146880154a) supplies algebra-parametric
thin-lens/Snell/dispersion receipts, not a solver.
CatastropheDiffractionNormalFormExact (be6b02656672759f1c5e093c940548a370f65236)
classifies supplied fold/Airy and cusp/Pearcey under explicit regime
receipt; no integral evaluator. MultiscaleApertureSynthesisKernelBridge
(428caaf2739a0394983bb33447f20a452db8bab3) separates phase alignment,
calibrated support, wavelength, noise and identifiability. Existing
FresnelAngularSpectrumPropagationExact, OpticalPhenomenaKernelBridge,
AsphericSagSurfaceNormalExact and wave/coherent owners remain the
appropriate physical seams. Do not infer general solver from receipts.
Thin-lens geometric circle of confusion c=a*f*|z-z_f|/[z*(z_f-f)]
for z,z_f>f is a footprint proposal; complete pixel x pupil visibility,
throughput and spectral enclosure required. Finite-aperture wave
diffraction remains even at exact focus; wave pupil amplitude and
mode power use correct normalization. Interface refraction, finite
source penumbra, straightedge diffraction and caustic normal forms
are distinct. Geometric shadow is not necessarily zero wavefield.
NIST DLMF 7.SB1 straightedge comparator; ITU-R P.526-16 passive
radio diffraction context only. Specific earlier radar edge-refractance
owner not recovered; donor lookup remains open, not claimed merged.
Formal acceptance requires analytic regime bounds, physical aperture
partition, complete observer residual and native correspondence,
not just new names. Native roadmap owns detailed visual and
matched-fidelity complexity gates. No SLR, CI or new execution.


## Caustic and multiscale world dynamics — 2026-12-10

Native controlling roadmap dd17eeb4 with heightfield continuation.
TrajectoryProjectionCausticExact.DetectorFluxPartition
(3c19d803/38fb2186/8ba1aac4) proves finite disjoint detector
support conservation and eroded/dilated pointwise guards on Nat
chart. For |g-f|<=delta on common source measure, eroded preimage
subset actual subset dilated; no inverse Jacobian at fold. Real/
signed measure and physical map correspondence remain open.
Existing AsphericCausticManipulationExact, InverseCausticNumerical-
ProducerExact and CatastropheDiffractionNormalFormExact are
receipt/design/normal-form owners; actual physical optical law,
complete branch cover, source measure, derivative transversality,
wave approximation and inverse-design residuals need producers.

CoarseDynamicsCommutatorExact.FiniteFluxSeam
(0e296520/bf0c3d94) proves shared-face balanced sum and explicit
mean-only and mass+quadratic nonfactorability. Same old block
mass 12 with incoming flux 1, uniform [4,4,4] -> 12,
[0,4,8] -> 9, permuted [8,4,0] -> 13. Identical unordered
moments do not recover ordered boundary flux. For n equal-volume
vectors M=sum u, Q=sum uu^T, nQ-MM^T=sum pair differences outer
products; local SymPy 3-vector/3-cell exact check, not general
formal tensor proof. Reuse original NS 369 Galerkin, signed curl
and triad donors, Lean #123, Agda #1279/#1543/#1291/#1551 and
NS369SimilarityCertificateReplay20261127.md. Clay continuum
obligations unchanged. No parallel theorem strategy or claimed
Lean/kernel acceptance.

Native caustic_chart 39b3472b/1e6e5831 and coarse_flow
ea206a1b/b3842178 implement finite selected fold bins, outward
sqrt/perturbation guards, scalar quantized flux and resident
coarse boundary step. e5a43cc4/7b46c620 adds piecewise affine
paraxial height-ray map, all branches and collapsed atoms,
local slope stencil changes at most two nodes/four segments;
one retained old/new endpoint receipt shared across bins.
Not an exact Snell or Navier-Stokes simulation; physical chart
registration, source normalization, owner/epoch and inverse
detector support remain open. Executed exact reference checks
34527+5802+22000=62329; no native/kernel execution. Visual
normal-form and scalar flow witness rendered and inspected,
committed in RTX native/tests/caustic_flow.svg. See native
roadmap for citations, hashes, exact test scope and complexity.

D0/D1 first native image unchanged. D2a-c bidirectional primary/
transport/aperture, D3 optical delta, D4 Vulkan, D5a physical
caustic and wave map producer with inverse design, D6a finite
incompressible Galerkin physics, D6b conservative 369 face/time
hierarchy and closure, D6c actual fluid-to-optics height/normal/
Snell/observer delta weld, D6d world integration. No camera-only
physical state pruning. Reuse Bishop pi enclosure and selected
CORE FFT under actual phase/normalization and boundary error.
No CI, SLR, GPU or new Clay proof claim.


## Attributed eight-paper cross-pollination — 2026-12-10

RTX roadmap 87931298 records original authors, DOI/version,
actual donor scope, finite implementation and unpaid physical
welds. No imported third-party code or independent credit claim.
Existing source registry entries in CausticFreeformSourceAtlasExact
3c320831 (Sun/Deng/Zhang, with original Zhou et al.), RTXReSTIRLodExact
c16b82af (Kern et al., Hong et al.), ShiftDiscreteWaveStep e52ea9e9
(Steinberg/Pharr), CoarseDynamicsCommutatorExact 9abd70d3
(Wang/Feng/Li/Zhu, Braun/Bender/Thuerey, Balty/Duponcheel/Chatelain).
Actual finite theorem bodies (not kernel checked):
AsphericCausticManipulationExact.PairedDetectorFlux 2f550049,
joint-to-marginal partition and two equal-marginal distinct-joint
counterexample; RTXReSTIRLodExact.guidedExpectation 12f07420,
reuse original finite conditional estimator equality under equal
corrected complete sums; ShiftDiscreteWaveStep.RegionalMomentAlgebra
4df85657, classical rational shear determinant/composition and
signed coherent power; CoarseDynamicsCommutatorExact.TemporalFluxComposition
6e83e22e, temporal shared flux, reflux, affine map composition/delta
and partition weight distributivity. No new postulates.

Native weighted and paired caustic observations 640a9b76,
resident detector ec26d7a5/4de4fb6a/f505a56f, bounded old/new
support ranges and sparse generation patch; wave d3300f76;
guided reservoir 38ebce30; time register 960cad1f and conservative
mass/momentum deposition c9f0976e. Independent Python/SymPy model
09dc16d3 executed 11803 checks, exact blob verified. Native
regressions and Agda kernel not executed. Paper algorithms not
fully formalized: actual OT and Snell residual, extended source
fit, SMS/photon path and sampling law, weak-local wave
correspondence, fluid map/pressure/advection and adaptive
vortex/phase-field producer remain. D0/D1 and native performance
acceptance unchanged. No Lean, SLR, CI or GPU changes.


## Physical surface-to-detector weld — 2026-12-10

Native dd1610b5 exact periodic linearized shallow-water
characteristic control, ad5de1a0 actual bounded planar
Snell/Fresnel facet and transactional old/new support,
3bed6a7c owner/predecessor WaterView; source native demo 6bfc6aa6.
Agda GeometricalOpticsRefractionLensPrismExact.VerticalIncidentFacet
58e25d00 proves tangential/normal projection numerators,
root-ratio monotonicity cross-product and affine endpoint
error. CoarseDynamicsCommutatorExact.LinearSurfaceConservation
ea9b3fd8 proves list-sum rotation and characteristic energy
identity. Classical sources attributed in native prior-art
ledger; original eight-paper attribution retained. No new
postulates, kernel/native execution or continuum theorem.
For vertical incidence on planar facet width d and height
difference h, a/b=n_i/n_t<1, R²=b²d²+(b²-a²)h², slope
h(R-ad)/(dR+ah²); separate facet branches, integer root
enclosure and nonnegative transmission. Same source measure,
half-open detector bin and eroded/dilated support reused.
Finite physical model only; real Snell normalization,
non-reentry/geometry and machine correspondence separate.
Linear wave exact transport at Courant 1 is not nonlinear NS
or long-wave validity for arbitrary initial data. Independent
reference b67ad652 6721 assertions (6000 high-precision optical
checks, 720 exact warm/cold and conservation, 1 symbolic);
203939 vs 320956 incidence visits. SVG 6c11462f generated,
viewed, corrected and re-viewed; no native rendering claim.
D6c remaining: validated free surface dynamics, 2D facet
pushforward and optical visibility, true caustic/wave regimes,
actual CIE/radiance and Frame/ResidentView coupling, adaptive
369/Galerkin solver and full paper producer obligations.
D0/D1 first native room and D4 Vulkan remain open. No CI,
SLR, Lean edits or master merge.


## D6c dispersive 2D surface and source triangle integration

Native eb9f0587 DispersiveSurface classical gravity-capillary mode
proposal, 6bea96cd/acbda9b2 bounded planar Snell/Fresnel source
triangle pullback, 471f1bfc retained facet-bin old endpoint rows,
df15c92c diagnostic native demo. No native run. Source measure
one per equal-area triangle, dyadic complete 4-way source partition,
barycentric map error, lower/upper unresolved area; no divide by
determinant, no exact native rational polygon clipping yet.
GeometricalOpticsRefractionLensPrismExact.PlanarFacetJacobian
6ab93962 determinant of I+c pp^T = 1+c||p||², root cross-product
and barycentric defect. CoarseDynamicsCommutatorExact.ModalEnergyAlgebra
ad595b5b rotation norm. No new postulates, not kernel checked.
Planar facet has no internal fold; smooth stationary-point Jacobian
I+(H+h)(1-a/b) Hessian(h) yields opposite determinant signs for
the selected two sinusoidal modes, rational sign controls, critical
point by continuity; fold classification, derivative/normal mesh
error and smooth-to-wave correspondence unpaid. Reference d6baec7c
2611 counted checks incl 500 exact polygon, 2100 high-precision
optics, five integer warm/cold and six symbolic/rational checks.
Warm cached 55069 vs cold 70813 subdivision visits (incl static
cold), 1689 retained reads, 500 final terms; not runtime. Viewed
visual d33828f3 with generator, exact blobs match. D0/D1 first
room unchanged. Reuse original Fourier/Bishop, 369 NS Galerkin,
phase/optical residual and eight-paper donor attribution. No SLR,
CI, GPU or Lean edits; no continuum or full-paper acceptance.

### Moving-only accounting and modal control reconciliation

Independent plane_water_modal_reference.py (blob
445b7bcd1cb9948d65c1bf10addef95eba618242) executed and pinned:
cold initial 12,720 subdivision nodes; four moving transitions
55,069 cold and exactly 55,069 warm NEW subdivision nodes;
static comparison 15,744 cold and zero warm subdivision nodes.
Thus the combined 70,813-to-55,069 count improvement is entirely
static replay. Cached moving optical work equals cold subdivision
work and additionally reads old terms; it is NOT a moving-scene
speedup. Native static call still samples the dense surface and
compares samples, not zero total work. Global traveling modes move
essentially every facet. Localized wave packets/physical support,
coarse source summaries and checked polygon clipping are next
distinct optimization obligations. Report matched moving/static
costs independently. Additional test: 49 exact rational rotation
cases and symbolic norm identity; independent NumPy FFT of 41
unrounded two-mode snapshots (different wavenumbers) preserves
zero mean and weighted spectral potential-energy diagnostic to
declared numerical tolerance. Angular frequencies 35.42408275
and 56.48232578 rad/s; quantization within half length unit.
This is not a native FFT or nonlinear conservation certificate.


## D6c exact source clipping and regional endpoint demand

Native e61d236b/65455b4f checked homogeneous rational source
polygon clipping with dyadic fallback; classical Sutherland and
Hodgman 1974 DOI 10.1145/360767.360802. 80dd666d/a9e73bd3/0cc791b7
retained 3x3 source tree with complete disjoint coverage,
affected ancestor refresh, source-only constructor and selected
rectangular query. 300504bf revision-bound conditional smooth
error. Exact original Agda owners:
TrajectoryProjectionCausticExact.RegionalPullbackAlgebra
ad762504 (homogeneous line, crossing, shoelace split, parent
replacement); GeometricalOpticsRefractionLensPrismExact.
SmoothProjectionResidual ca5e2efe (same-source ray-map residual).
No new postulates; kernel acceptance open. Conditional analytic
height/gradient error Ld²+eps and 2Ld+3eps/d, Snell slope
nonexpansive, displacement <= height error+(D+A) gradient
error; Fresnel radius <=min(1,12 gradient error). Source
evidence/real proof and adaptive geometry producer remain open.
Native roadmap owns full derivation, scope and accounting.
Reference aee5e07c 4387 exact assertions, 113 overflow
fallbacks; moving-only depth 5 70531 clip/guard steps vs 237901
dyadic visits, 17.13 width ratio, not runtime. At depth 3 more
clip steps. 49bd5afe regional 214 exact checks and 4000 sampled
quadratic controls, one symbolic; 144 selected rects 4869 region
visits/1778 facet leaves vs 209952 flat tests. Synthetic local
edits, not fluid performance. Visual 0af72d94 and generator
e38ef8e3 inspected and hash verified. No native/kernel/GPU run.
D0/D1 remain; next same-source adaptive geometry and actual
camera/Frame integration, Bishop/CORE phase evidence and NS369
physical closure. Attribution and prior paper scope unchanged.


## Camera-conditioned optical demand and resident frame integration

RTX specialist branch: d99917b5 producer support receipt;
8829def1/d252356c/f795e9fc/45602f44 actual camera/finite pupil,
unique rectangle and inverse dependency cache, old/new support
range union, original Frame/ResidentView/CIE and conditional
smooth review. 0415df7b original shift primitive generalized.
6ddc746c projection subunit grid with world-unit support and
same physical source measure. Native example 8f636b6b unrun.
Agda original GeometricalOpticsRefractionLensPrismExact.
CameraFootprintAlgebra 663d34a2 rational thin-lens numerator,
focus collapse, shared footprint, principal shift, spectral
factor, weighted revision. No new postulates or kernel run.
Original PBRT (Pharr/Jakob/Humphreys 4e) and CIE 018:2019 Table6
attribution, DOI 10.25039/CIE.DS.xvudnb9b; native roadmap owns
complete source/scope ledger. Independent camera 8582 exact
reference checks; 2053 principal shift and 18000 high-precision
optics/support checks, viewed visual exact blob
3536082987fa48e91c52eb09ee4ba68046cd3918. Six synthetic visible
edits 54 vs576 footprint queries, not runtime. Scale64 numerical
reference single-code 660/676 focused/defocused and669/676
moving, not native admission (includes background). Prior 2611
default projection reference unchanged. Native and kernel
acceptance outstanding. D0/D1 actual room and camera run
immediate; D2/D3 general visibility/continuous pupil/radiometry,
authenticated local Bishop/CORE phase/curvature, same-source
adaptive mesh and admission-driven refinement; D6 NS369 actual
nonlinear closure, D4 Vulkan. No CI, GPU, SLR or master changes.


## Shared camera source/demand and selective arithmetic

RTX batch ab74dbb2/51af2da2 complete pair-cut with per-demand
lazy source upper, median demand hierarchy, resumable heap,
regular translated lattice acquisition. 26209f6a local finer
projection from retained nodal geometry; camera 0be433f9/
37582f7e complete lattice dispatch, progressive Frame, explicit
positive/uncertain/dark metrics and same-revision precision
meet overlay. Restore before source/lens/camera/smooth change.
Agda bf136982 original TrajectoryProjectionCausticExact.
SharedPairCutAlgebra parent upper, demand ancestry, Nat monotonic
endpoints, weighted replacement and lattice scale identities.
No new postulates or kernel acceptance. Classical dual-tree
Curtin et al ICML2013 PMLR28(3),1435–1443,
https://proceedings.mlr.press/v28/curtin13.html, original
attribution preserved. 27,444 counted batch checks including
repeated snapshots;8,784 lattice/precision checks (4,532 exact
lattice comparisons,196 interval meets,4,056 status controls).
Focused415 vs10,500 region visits, separate748 rows,1405 keys,
676 index links, same98,330 integration steps, not runtime.
Confirmed illuminated reference384/400,544/560,493/500;
focused precision256 selected16 demands,120/648 facets,
392/400; further1024 plateau. Viewed visual09a9bfce exact blob
328d30587df66f6bc09916d8495f8f2e3836424f. Demo9c1a0205
unrun. D0/D1 native room and progressive camera immediate,
D2/D3 native lit support and matched actual work/time/memory,
authenticated physical phase/curvature and adaptive mesh,
general optics, NS369 and Vulkan outstanding. Native roadmap
owns exact accounting and prior-art scope. No CI/GPU/SLR/master.


## Native D0–D3 execution priority

RTX 3eed0559 independent scalar footprint/colour audit;
b765f35d camera admission and full replay controls;
2c2800cc room nonvacuous matched-coverage controls;
a3a16627 local offline Python qualification driver. Driver
self-tests executed (4 methods); existing batch 27,444 and
lattice/precision 8,784 counted reference checks rerun.
No Rust compiler/toolchain in execution environment; actual
driver preflight blocked D0 and left D1–D3 not_run. No native
or Agda/Lean acceptance, no new theorem claimed. RTX roadmap
owns detailed gate criteria and native run instructions.
D0–D3 take precedence over adaptive physical expansion,
persistent finer overlays across edits and Vulkan D4.
## Atmospheric physical-operator cross-pollination

See [Atmospheric P0: directly acquired coarse Maxwell operators](AtmosphericCoarseOperatorsP020261210.md) for the direct separable transfer and compatible spatial Galerkin cut, including the distinction between observer accuracy and full-state dynamical error. This is an atmospheric consumer, not a change of renderer ownership.
