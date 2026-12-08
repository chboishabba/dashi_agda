# RTX finite visibility frontier P0 — 2026-12-08

Native: [SLR #90](https://github.com/chboishabba/slr/pull/90), based on main 91126da3.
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
