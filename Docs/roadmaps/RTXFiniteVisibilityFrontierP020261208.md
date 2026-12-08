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
