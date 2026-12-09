# §144 — Represented-matroid discovery, sparse fundamental components, and conditioned width

Status: implemented optional source producer and original-section integration; bounded executable qualification. Full Choi–Korhonen–Oum fixed-parameter solver/refinement, native Agda/Lean acceptance, ordinary-machine clock and unrestricted acquisition remain open. No default promotion.

## 1. Exact donor weld

Let A be the original active binary incidence matrix considered over F3, t the original target, and U_I its column span restricted to I. The connectivity of the represented column matroid, using the donor's unshifted convention, is

    lambda(I)=rank A_I+rank A_complement-rank A
             =dim(U_I intersect U_complement)
             =dim(A_I P_I ker A).

The last equality is §143, not a new relaxation. Choose a basis B and standardize on the image of A; row operations followed by deleting zero rows induce an injective linear map on that image. In original column coordinates the standard representation is [I|D]. For a cut I,J, the rank of A_I is |B intersect I|+rank D[B intersect J, I minus B], and the complementary formula is symmetric. Consequently lambda(I)=rank G[I,J] for G=[[0,D],[D^T,0]], in the basis/nonbasis ordering.

Choi, Korhonen and Oum, Branch-width of represented matroids in matrix multiplication time, [arXiv:2605.14428v2](https://arxiv.org/abs/2605.14428v2), §§3–5, revised 13 July 2026, gives exact fixed-parameter discovery/refusal with O_(k,F)(n^2)+O(mn min(m,n)^(omega-2)) time for rectangular matrices. Their graph reduction uses one original vertex and a star leaf per actually occurring nonzero entry value; for F3 the entry graph has at most 3n vertices. Same-colour star leaves are connected for each nonzero symmetric entry. Restrict a binary entry-graph tree to original vertices, suppress empty/unary branches, and recover original variable IDs. Their entry graph width is bounded by 2(3^k-1) on a represented matroid of width k; projection of a graph tree of width h gives a matrix tree of width <=2^h+h-1. Their full algorithm uses a graph rank-width producer followed by finite-field refinement. Neither that graph solver nor the refinement is implemented here. The reference producer uses standard form, component factoring, bounded coalescence and complete subset recurrence for components of at most 12 elements. Its exact width refusals are diagnostic only; the original solver never interprets width refusal as unsatisfiability.

## 2. Sparse standardization and fundamental components

Maintain normalized sparse pivots z_i with original basis coefficient provenance p_i such that z_i=A_B p_i. For a new column a_j, start z=a_j and p=0; invariant z=a_j-A_B p. When a pivot with coefficient f is used, z becomes z-f z_i and p becomes p+f p_i. A nonzero remainder creates a normalized pivot with provenance f(e_j-p) (f=1 or 2, hence its own inverse in F3). A zero remainder gives a_j=A_B p. The independent pivots establish the basis, and dependent coefficients form D. This preserves actual original IDs; it does not transform integer exact-cover constraints.

Construct the fundamental bipartite graph on original column IDs, with a basis/nonbasis edge iff D_ij is nonzero. Its connected components partition basis row coordinates: after permuting columns and basis rows, D is block diagonal, with isolated basis/nonbasis elements allowed. For a union of complete components, every standardized vector from its span is supported on its own basis row block; the complementary span is supported on disjoint basis rows. Their intersection is zero, and injectivity on the original image transports zero intersection back to the original coordinates. For an arbitrary cut splitting a component, contributions from distinct components sum directly, so the total cut width is the sum of component cut widths. The branch-width of the full representation is the maximum component branch-width: restrict any tree to one component to obtain the lower bound; join component trees by a binary tree of whole components for the upper bound. All intercomponent cuts have width zero.

If the affine field system is inhabited, §143 gives a singleton compatible boundary on any whole-component union. This does NOT authorize integer Boolean product without checking the original labels: distinct components can share original rows, and modular sums can hide integer overlap. The existing exact integer-disjointness, target, witness and proof guards are retained. The Agda owner PNPF3CollectiveNormalExact now contains CoordinateSeparated144, equalSeparated144, ZeroWidthChart144.uniqueLabel, and RestrictedIntersection144.embed. The coordinate separation witness is explicit; native standardization-to-separation and dimension reification are not claimed.

## 3. Adaptive conditioning: monotone residual geometry, nonmonotone search expenditure

For a source conditioned by fixed original variables, let V' be its surviving active original columns. At any inherited cut I, the surviving left and right images are subspaces of the original corresponding images. Hence the surviving intersection embeds in the original intersection, so d_{I intersect V'} <= d_I. Restrict an existing decomposition by pruning deleted leaves and suppressing unary nodes; each surviving cut is inherited and width never increases. For positive exact-cover selection, fixing a column true removes its occupied rows and excludes all overlapping columns. The surviving columns have zero entries on those removed rows; deleting those zero coordinates preserves their column relations. Fixing false merely removes the column. Thus each branch's actual residual geometry is a restriction, not arbitrary projection of a Boolean system. Rebuild or retain target offset, and validate original blockers before reusing any negative receipt. Fixed units and removed free columns require the existing multiplicity normalization.

A disjoint conditioning tree of depth h with all leaves width <=k has <=2^h leaves. Given the original source constraints, complete conditioning, and width producer on each leaf, the section cost is bounded by the sum of the charged per-leaf discovery, chart, Boolean fold, arithmetic and proof costs. Fixed h,k or a polynomial number of residuals with fixed k yields a restricted polynomial route, not a general polynomial algorithm. Neither universal width reduction by shallow conditioning nor a polynomial leaf count is established. The adaptive branching producer itself is still outstanding. The 7,408 deletion comparisons below are bounded checks of the intersection inequality, not the proof of universal acquisition.

## 4. Qualification and performance

Module: scripts/check_pnp_matroid_discovery_20261209.js. Original receiver: scripts/check_pnp_rooted_hypergraph_trade_20261208.js. Option coverF3MatroidDiscovery is a nonnegative logical budget; the pass may spend at most half the remaining local allowance. Failed discovery leaves the prior candidate trees intact. Full original tree validation, global kernel chart and integer fold still execute independently. Component discovery uses deterministic coalescence, and exact subset recurrence on small components if greedy merges fail; this is not the donor FPT bound. Logical costs are not native timing or a complete bit-machine account.

First dense discovery: 137 original receiver controls, 133 discovered trees, 3 budget refusals, 1 not invoked. 16 nested blocks exhausted 299990 discovery work. Sparse component discovery: 137 controls, 135 trees, 1 explicit budget refusal, 1 not invoked; discovery on 16 nested blocks uses 5227, actual all-in work98730 vs baseline100015. Rotated source98897 vs100446. Small 3/4/8-block controls still cost more overall. Module self-test: 7408 independent cut equality comparisons, 7408 aligned entry-graph bound checks, 7408 deletion comparisons, 338 verified positive width trees, 62 checked width refusals, 100 original-column entry-tree projections. The exact small oracle enumerates rooted splits and uses independent column elimination.

Final interleaved campaign adds 3 controls with original column roles and first-row sweep interleaved, keeping the same original cover counts. Total140 controls, 138 trees, 1 explicit budget refusal, 1 not invoked, 139 global completions and17 independently replayed empty roots. Matched allowance4M:

| Blocks | Exact count | §143 baseline | §144 all-in | Discovery only |
|---:|---:|---:|---:|---:|
| 8 | 256 | 262441 (fallback) | 31795 | 2235 |
| 16 | 65536 | UNKNOWN at4000000 | 99329 | 5227 |
| 32 | 4294967296 | UNKNOWN at4000000 | 349003 | 13515 |

The baseline refuses its candidate trees, not the existence of a good decomposition. This is a source-order robustness result for structured families. No dense general-source win or universal bounded-width claim. Tests executed fetched CommonJS source in isolated V8, not native Node, Agda, Lean or CI. No default promotion.

Receipts: [first discovery](../../scripts/receipts/pnp_matroid_discovery_20261209.json), [sparse components](../../scripts/receipts/pnp_matroid_component_discovery_20261209.json), [interleaved discovery](../../scripts/receipts/pnp_matroid_interleaved_discovery_20261209.json).

## 5. Remaining terminal obligations

C1: full FPT donor graph/refinement integration and charged adaptive nonlinear conditioning on the remaining genuinely connected matroid components; no uniform affordable acquisition yet. C2: native fixed-code original checker and common ordinary-machine clock. H1: universal calibrated original-machine failure, not width refusal. H2: native universal conditional composition, D=1440 max(1,p)^2 unchanged. S1: universal successful-bound existence. Both Clay directions remain open.
