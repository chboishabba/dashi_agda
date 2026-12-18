# Non-backtracking squarefree transfer and direct parity character P0

**Ownership correction (2026-12-08):** All Sudoku native work belongs in this DASHI formal-and-bridge lane, `experiments/sudoku-native` (package `dashi-sudoku`), not SensibLaw. SLR PR #88 is closed unmerged with zero changed files. Migration commit `15b9dfcf63ef387339fb5d29733e3fe98b8d3f33` preserved all 16 original blob hashes. Historical SLR references below are provenance only, not active dependencies. No sibling game-kernel or SLR integration is planned. No CI. Native and kernel acceptance remain open.

2026-12-08 — controlling extension of SudokuWholeGeometryP0.md

## 1. Actual correction / whole cut

The old band producer enumerated individual interior covers and only
then merged by boundary. This is unnecessary. Reuse the original
six-coordinate incidence, band owner, capPlus/capTimes, productive
boundary gluing, DSCP wire and native support consumer. For every
uncovered cell c, define the factor
 F_c = sum_{i in live(c)} t^{I(i) \ {c}}.
The three noncell coordinates represent row-digit, column-digit,
box-digit. In the squarefree algebra t_q^2=0, multiplication by a
term is disjoint union of occupied coordinates, otherwise zero.
An internal row has a last possible incident cell factor. At that
layer reject states without its occupancy and remove its bit from
the frontier; a row with no incident factor is immediate zero.
Boundary rows never expire. A layer key is the exact occupancy on
remaining rows, not a heuristic count or spectrum.

Induction invariant: each coefficient aggregates exactly the prefixes
of the fixed cell order with no repeated noncell incidence, all expired
obligations paid, and this retained occupancy. The empty product has
one empty prefix. Each prefix has exactly one last candidate and
predecessor prefix, so extension is disjoint; merging equal keys adds
counts. Every future term has no incidence to retired rows (last-use
definition), so it tests exactly the retained state. Hence forgetting
cannot revive a collision or lose an unpaid obligation. At the last
layer only column-digit occupancy remains; this is precisely the
existing band table. Complementary join then gives global 0/1/many.

For the full-support consumer use payload (c,U): cap count c at two;
U is union of candidate marks over ALL contributing prefixes.
Addition is (cap(c+d), U union V); product is zero if either count
zero, otherwise (cap(cd), U union V). Keep up to two distinct
witnesses separately, never derive support from these two.
Local transition adds the chosen candidate to every contributing
prefix. The support union is exact because future compatibility depends
only on retained occupancy. At global join OR supports of all productive
boundary keys, not just the first two global witnesses. No second
interior enumeration or speculative assignment is required.
This is a deterministic layer dynamic program, not a polynomial
complexity theorem: nonzero coefficient width may grow exponentially.

DASHI/Mathematics/SudokuSquarefreeFrontierExact.agda: actual Boolean
retirement collision equivalence and paid-before-retirement receiver,
support merge and candidate extension directions. Reuse the existing
SudokuBandBoundaryJoin assembly and capped arithmetic. Finite-map
iteration/last-use scheduling and native simulation still kernel-open.

## 2. Stronger spectral weld: XOR no-alias at full degree

The previous warning that ordinary XOR cannot be used was too broad.
Let k be remaining cells, U the noncell uncovered rows. Every complete
choice of one live candidate per cell contributes exactly 3k nonnegative
occupancy units, all on U. The residual after compatible selections has
|U|=3k. If the XOR of term bit vectors equals 1_U, every occupancy
is odd and therefore at least one. Their sum equals |U|, so each is
exactly one. Conversely an exact cover has precisely that parity.
Thus XOR character extraction at the FULL DEGREE target is exact.
This also applies to joining complete band masks of fixed degree
when the target weight equals the sum of those degrees.
It does NOT justify dropping collision checks at intermediate layers,
unbalanced residuals, or arbitrary subset targets.

Choose per-cell baseline term v_c0, let a0=XOR_c v_c0. The differences
delta_cd=v_cd XOR v_c0 span H over F2. The target difference
beta=1_U XOR a0 must lie in H, or no completion exists. Use exact
echelon basis coordinates in F2^r, r=dim(H). Orthogonality gives
  N=2^(-r) sum_{w in F2^r} (-1)^(w dot beta)
      product_c sum_d (-1)^(w dot delta_cd).
This is an exact integer coefficient, not phase retrieval by magnitude.
The count conditioned on a candidate (c,d) is the same expression
with the c factor replaced by its single character. All such
marginals are accumulated in the same frequency pass by prefix/suffix
products, with no division by a possibly zero factor. Candidate support
is positive conditional count. Use exact signed sums; capping before
cancellation would be incorrect. A verified unique count with its
support determines the board. Multiple witness construction is
provided by sparse transfer, not claimed from the count-only API.
Generalized ternary-character version follows the same positivity
argument when every occupancy is 1 modulo 3; parity is cheaper here.

DASHI/Mathematics/SudokuParityDegreeSaturation.agda writes the actual
nonnegative odd-count/full-degree no-alias lemma. Orthogonality and
affine span compiler must still attach to #1576's exact character owner;
native code implements a local reference, not a duplicate generalized FFT.

## 3. Native implementation and proof wire

DASHI Agda experiments/sudoku-native/src/certified/transfer.rs:
- Fixed row-major sparse squarefree factor transfer, six u64 occupancy
  words and twelve u64 candidate support words, cap 50,000 states per
  layer, order 1..3. Reverse cell-order receiver recomputes keys/capped
  counts and validates retained witnesses. This is an alternate order
  of the same recurrence, not a separate formal verification.
- solve_transfer: deterministic singleton prefix, coefficient terminal,
  no speculative fallback. Refusal returns BudgetExhausted, no proof,
  no support claims. Node::Transfer (DSCP v1 tag 6) reuses original
  band proof payload and verifies via transfer, not recursive enumeration.
  verify_transfer_support independently reconstructs original clues,
  verifies every prefix choice is literally forced, recomputes all
  support from reverse-order transfer. It rejects multi-branch/legacy
  band proof claims of full support. Wire contains witnesses and keys,
  not a trusted support vector.
- TransferSession: two immutable exact local key/relation entries per
  band. Key is authoritative band live mask and uncovered internal
  rows, not a hash or a scalar spectrum. Global boundary is joined
  anew. On miss forward/reverse relation counts/support checked per key;
  on hit reuse Arc relation; rollback may reuse retained older state.
  Source-written native regression for identical input, changed clues,
  rollback and wire replay. Cache cap is entries/states, not complete
  memory accounting. Any returned wire remains independently replayable.
  No incremental segment-product tree yet: changed bands rebuild.
- certified/character.rs: exact rank basis, explicit 3k degree guard,
  bounded rank <=20, checked i128 signed totals and conditional counts.
  Rank miss, budget or overflow produces no count or support. No
  speculative fallback. character_count computes exact count and support,
  not a two-witness proof wire. Basis row arithmetic and allocations
  not fully charged. A non-affine target certifies zero even above cap.
- sudoku-p0 runner now includes character, transfer with support wire
  replay, and cold/warm session runs, plus all prior comparators.

## 4. Executed evidence (independent BigInt code this turn)

scripts/sudoku_frontier_transfer_probe.js: executed the campaign
function in the local JS tool, then committed that body with a node
wrapper. No claim that the final file bytes were executed separately.
512 seeded 4x4 clue sets against all 288 completed boards:
71 zero / 200 unique / 241 multiple, count and ALL support matched.
Forward/reverse order agreed on EVERY local boundary coefficient
(count and full support); 113520 forward attempted transitions,
114368 reverse, 6128 forward merges, 2831 joins.

Hard 9x9 same previous fixture:
24 selected, 216 live. 136/250/6582 keys, forward transitions
3819/5458/220528, merges 12/10/2730, peak single-layer states
144/250/7998; reverse transitions 3845/7576/232968, same exact
counts/support per key. 34000 pair checks, unique count, 81 support.
No speculative assignment traversal. Row-major vs naive MRV
forward transitions 229805 vs 324485, same final key counts.
No measured speed gain: old band enumeration and direct MRV
used 40719 and 1378 visits respectively, not the same work unit.
Transfer uses more compressed state arithmetic and gives count/support
in one pass; actual elapsed/RSS/native comparison remains unpaid.

scripts/sudoku_walsh_coefficient_probe.js: executed campaign body,
committed body + wrapper. 128 seeded 4x4 clue sets; 126 admitted
(16 zero, 78 unique, 32 multiple), 2 rank refusals, 158726 frequencies,
max encountered rank 18, admitted cap 16. Every paid exact count and
support matched all 288-board oracle. Prior cap-two collision fixture
1003200000000000: rank10, 1024 frequencies, exact six completions,
30 supported candidates. Empty 4x4 rank24; hard 9x9 rank97 (57
unfilled cells, 107-bit raw domain-product), direct Walsh refused.
Therefore dense global character traversal is not an affordable
hard-puzzle route, despite exactness. Use sparse transfer or costed
low-rank regional character selection.

## 5. Reconciled P0 and next actual defects

Mathematical finite no-backtracking transfer and full-degree character
identity written; native source and independent arithmetic controls
present. Remaining exact acceptance gates:
1. native Rust compile/test, Agda kernel checks of this and all prior
   Sudoku modules; no local compiler or CI used.
2. actual finite-map recurrence/last-use schedule and parity-orthogonality
   proof lowering, native/wire correspondence; direct character proof
   wire and full multiple-witness character consumer remain separate.
3. verify native transfer/cache/certificate tamper controls and byte
   replay. Current JS probes do not verify Rust or Agda or native cache.
4. General dynamic boundary words beyond order3; costed sparse
   join/segment factorization; incremental affected factor and join
   updates instead of whole-band recompilation on miss. Shared #89
   resource meter and #1576 character compiler only after source
   convergence; charge allocations, cache comparisons, table cloning,
   support OR, failed attempts, proof encoding/decoding and replay.
5. Run real external comparator suite with equal consumer (count-to-two,
   one witness, all support), wall time and peak bytes. No speed or
   polynomial claim. Fixed layer width is the explicit mathematical
   resource, not erased by calling the operation a convolution.
6. Generalized Boolean C1/C2 cost remains separate #1548: neither
   exact character identity nor exact transfer implies uniform
   polynomial acquisition. Work bounds O(sum_j width_j * |D_j|)
   for sparse factor transitions plus joins, support payload and
   witness storage; O(2^r * (terms + cells)) signed character arithmetic,
   with exact integer bit costs. Bounded refusal explicit.

Prior art: Dechter, Bucket Elimination (1999), DOI
10.1016/S0004-3702(99)00059-4; Kawahara/Inoue/Iwashita/Minato,
Frontier-Based Search (2017), DOI 10.1587/transfun.E100.A.1773;
Kimmig/Van den Broeck/De Raedt, Algebraic Model Counting (2017),
https://arxiv.org/abs/1211.4475. Classical dynamic programming,
squarefree polynomial/finite group characters and semiring
model counting are prior art. DASHI/Johl Brown for this six-coordinate
geometry, same-source degree-saturation correction, consumer-relative
support and incremental retained boundary integration.


## Regional box separator cut — 2026-12-08

The complete original band transfer is retained as comparator. The regional
producer splits each band into box factors. A box coefficient retains the
joint pair (row-digit mask, column-digit mask), not its separate marginals.
Cell-first transfer retires box-digit fibres; the replay instead processes
uncovered box-digit fibres and retires cells. Both preserve disjointness in
the remaining occupancy. The local key decoder uses each required digit's
unique row and column marker, checks the intersection against the live mask,
and checks exact cell occupancy and both reconstructed boundary masks.
Consequently each complete joint box key has coefficient 0 or 1; the
native producer validates that property against its propagated witnesses and
full support. This eliminates the need for a character sum for a *selected*
box coefficient, but does not eliminate the cost of acquiring all relevant
keys.

Horizontal and vertical line semijoins project each box's joint key onto the
appropriate interface, compute all disjoint exact complement tuples, and
retain only keys with a line witness. A global solution supplies such a
tuple in every line, so repeated deletion cannot remove a global solution.
The fixed point alone is not assumed sufficient. A horizontal product
reconstructs complete band coefficients, followed by the existing whole-board
column complement join. Positive counts and full candidate support propagate
together. DSCP tag 7 records the regional terminal. Replay reconstructs
the regional relations with digit-first factors, recomputes line filtering,
checks the submitted retained witnesses and capped counts and evaluates the
full support. All bounds/refusals remain explicit.

Incremental acquisition: RegionalSession caches only *unfiltered* exact box
relations with full local cell, required-fibre and live-candidate keys.
Two immutable entries per box allow exact rollback. Filtering and joins
are recomputed on the current global residual: a previously excluded key
is not assumed excluded after reopening. Changed boxes still rebuild;
persistent factor subproducts and incremental global join invalidation
remain open.

Executed independent BigInt controls (scripts/sudoku_regional_box_probe.js):
512 4x4 cases, 71 UNSAT / 200 unique / 241 multiple, identical complete
support and capped count to the 288-board oracle; reverse order agrees
on retained coefficients. Hard fixture: 19,688 box transfer attempts
versus 229,805 prior whole-band attempts, 841 keys deleted over two passes,
box key sizes 24/19/20/18/30/56/48/1280/60 -> 23/19/18/18/30/35/36/475/60,
3,849 line complement checks, 3,307 horizontal products, 25,296 final
join checks, 9,688 filter slots. Band key sizes 136/186/2028; unique and
81 supported candidates. These count unlike operations separately and do
not establish elapsed time superiority.

Independent cell/digit orientation and direct inverse controls
(scripts/sudoku_box_inverse_probe.js): 512 cases, 8,676 complete box
keys, 49,465 cell-first and 49,968 digit-first attempts; hard fixture
1,555 keys, 19,688 cell-first and 31,016 digit-first attempts. Every
key has coefficient one, direct reconstruction and support agree.
The original rank-97 direct dense Walsh obstruction remains; box affine
ranks 14/13/14/13/15/18/16/27/18. No full dense regional transform is
required in this path. The direct inverse is specific to complete joint
box markers, not arbitrary spectral projections.

Formal owner: SudokuBoxJointCoefficient.agda uses original indexed
carrier and local box-digit uniqueness to prove marker intersection and
two-way key determination. Finite bitmask bridge, line complement
enumeration completeness and fixed-point preservation simulation remain
kernel acceptance obligations. Existing squarefree retirement and band
boundary owners remain controlling. No generic inverse assumption.

Native owner: DASHI Agda experiments/sudoku-native/src/certified/regional.rs, shared transfer kernel,
selected_box_coefficient, solve_regional, RegionalSession, DSCP tag 7,
full-support receiver and sudoku-p0 runner. Native tests source-written;
toolchains unavailable locally. All Rust/Agda acceptance, actual memory
and runtime comparison, shared donor compiler/resource ledger integration,
incremental changed-factor subproducts, generalized boundary words and
uniform polynomial Boolean acquisition remain explicitly unpaid.

## Interface-first continuation

Acquire each box's necessary row and column signatures separately: each uncovered digit picks a row (column) with at least one live incident candidate, and each row (column) has capacity equal to its uncovered box cells. The total digit count equals the sum of capacities, so all capacity inequalities saturate. Every local cover projects to both axis relations. Exact line complement joins on each axis retain every projection of every global cover. Cross the remaining axis keys and use the already-proved direct joint-key inverse to reject non-live, colliding or incomplete interiors. Then apply the existing joint semijoin and final exact join. This is an outer projection followed by exact inverse, not an assumption that independent axis keys suffice. Reuse regional DSCP node and digit-first replay. Hard fixture independent coarse experiment: 4,069 axis transitions; 2,156 line checks; 11,340 candidate joint-key decodes; valid box keys 24/19/20/18/30/56/48/974/60. The count is not yet a runtime advantage: each decoder has its own cost. Native source written; see complete independent campaign below. Native compilation remains open.

### Executed interface-first terminal campaign

Independent BigInt campaign retained at scripts/sudoku_interface_first_probe.js (commit d11f319a38996127a3b5dd1d2615eddc5ee038c6). Executed campaign body in tool session; no separate exact committed-byte execution receipt claimed. All 512 clue sets matched all 288-board oracle: 71 zero, 200 unique, 241 multiple, exact full support. Aggregate work: 23658 axis transitions, 3764 coarse line checks, 12331 direct decodes, 5728 joint line checks, 11839 products, 2831 final joins. Hard fixture: 4069 axis transitions, 2156 coarse line checks, 11340 decodes, 3849 joint line checks, 3307 horizontal products, 25296 final joins. 32 coarse column keys removed from largest box (174 to 142); 306 valid joint keys avoided before subsequent semijoin. Final box sizes 23/19/18/18/30/35/36/475/60 and band sizes 136/186/2028 match previous regional experiment. One solution and exactly 81 supported candidates. No claim these unlike operations cost the same; the decoder currently scans digit markers, so wall time may not improve.

Exact prefilter weld: let J be the finite tuple of full joint box relations, L the relaxed axis relations. Each projection of J is a subset of L by digit incidence and cell capacities. Every joint line-compatible key survives the coarse line filter on L. Let F be the monotone contracting simultaneous joint semijoin. Its greatest fixed point below J is contained in the coarse-decoded relation J' (and J' subset J). Therefore iterating F below J' obtains the same greatest fixed point; fair sequential finite line deletion has the same result. This is why existing digit-first regional proof replay checks the same retained band tables. No claim of global sufficiency of that fixed point. Remaining exact proof lowering: finite capacities/degree sum, monotonicity and finite fixed-point induction, native compiler and kernel execution, measured acquisition admission and true changed-factor subproduct updates. All future work in experiments/sudoku-native, no SLR dependency.


## P vs NP exact row-span / reverse-demand weld — 2026-12-08

Authoritative source remains experiments/sudoku-native in DASHI Agda #1583.
No SLR dependency or writes. Read actual #1548 head
fa4ddbe4538dbf034cda22b85b8ea109ce9943b6, especially
[relative Gram](https://github.com/chboishabba/dashi_agda/blob/fa4ddbe4538dbf034cda22b85b8ea109ce9943b6/Docs/proofs/PNPRelativeGramReopening20261208.md),
[quadratic Gauss equation rank](https://github.com/chboishabba/dashi_agda/blob/fa4ddbe4538dbf034cda22b85b8ea109ce9943b6/Docs/proofs/PNPQuadraticGaussEquationRank20261208.md),
[common isotropic extension](https://github.com/chboishabba/dashi_agda/blob/fa4ddbe4538dbf034cda22b85b8ea109ce9943b6/Docs/proofs/PNPCommonIsotropicExtension20261208.md),
PNPQuadraticMobiusExact, PNPDualSyndromeFourierExact,
PNPDAGCachedDemandExact, PNPDAGCutsetFactorizationExact,
PNPConsumerAffineBackdoorExact and PNPTerminalAffineCoverExact.
These are pinned source owners, not assumed kernel receipts or imports
from an unmerged sibling. The actual donor signed F3 problem differs
from the Sudoku Boolean F2 residual; reuse the chart and row-span
method, not an unproved characteristic-changing identification.
Classical Gaussian elimination, Boolean polynomial algebra/XL,
finite-field characters, and incremental semijoin reduction retain
prior-art attribution; DASHI/Johl Brown for the exact source and
consumer integration.

For every original uncovered constraint, XOR of live selections is 1;
every distinct incident pair has product 0. This is iff exact cover on
the Boolean carrier. Linear echelon gives a bijective chart x=a+Bz.
Substitute each original pair product, using z_i^2=z_i. The full
coefficient row includes constant, linear, and unordered degree-two
coordinates. Highest-pivot row echelon detects constant 1 or all
independent linear consequences (pivots within the affine prefix).
Contract those and recompile the original products; every productive
round strictly lowers chart dimension. Constant-zero candidates are
excluded; constant-one candidates exclude original conflicts.
At the final lift, query each non-incidence pair in the same box:
if xi*xj belongs to the row span, exclude co-selection; if xi*xj+xi
belongs, xi implies xj. No rule is emitted from an already removed
candidate. Reconstruct selected joint keys with the original direct
inverse; filter their actual candidate set by these rules. This is
a necessary contraction, not a complete quadratic decision theorem.
The entire original global solution set is unchanged.

Implementation: certified/quadratic.rs, solve_quadratic_regional,
DSCP tag 8; dimension cap 96 for quadratic lift, charged packed-word
elimination, products, pair queries, rule checks; refusal remains
BudgetExhausted. Contradiction node uses empty table payload iff
recomputed original necessary contradiction. Regional count and full
support replay recompute original row contraction and relative pair
rules, then digit-first transfer and full sweep. This is deterministic
recomputation, NOT a succinct separately checked row-operation witness.
Existing quadratic modes and other solvers remain comparators.
Formal SudokuBooleanQuadraticExact.agda proves odd parity + pair-zero
iff exactly one, relative product receivers, and vector XOR row
addition evaluation/soundness. Affine chart substitution, packed
monomial address, complete echelon witness and native/kernel
correspondence still require acceptance.

Reverse-demand semijoin: maintain both row and column projected key
multiplicities of each actual joint relation. Processing a line removes
only keys not belonging to any disjoint complement tuple. Every
compatible tuple remains after that deletion, so its own projected
constraint is fixed. A perpendicular line can become dirty only
when a deleted joint key removes its last witness of the opposite
projected key. Wake that exact opposite line once; initialized with
all lines, queue emptiness certifies every line is fixed. Counts are
updated on each deletion. Finite descending relations and monotonicity
give the same greatest fixed point as fair whole sweeps. Receiver
retains old sweeps, not the same queue. No global sufficiency claimed.
Cache across revisions still retains original unfiltered box factors;
queue work is incremental within one contraction. Actual cross-revision
join state and intra-box factor subproducts remain open.

Executed independent JS/BigInt bodies, retained in:
- scripts/sudoku_pnp_quadratic_probe.js: 512 cases against all 288
  completed 4x4 boards; 14303 original valid models preserved. 71
  root contradictions, no new contradiction after singleton closure,
  7 productive cases, 23 removals, 13 extra linear constraints,
  25908 non-incidence pair queries, 791 unordered exclusions and
  3996 directed implications; all original models satisfy all rules.
  Hard residual: 216 live, 62 free -> 61; 1363 original product rows,
  ranks 507 then 492; candidate 683 excluded. 2073 non-incidence
  pair queries, 20 unordered exclusions, 73 implications after
  removing dead coordinates. 118 original box keys eliminated by
  the candidate exclusion; 23 additional keys by pair rules. Earlier
  exploratory 106 directed pair exclusions included dead-coordinate
  tautologies and must not be quoted as nontrivial rules.
  Independent complete direct search retained the same unique board.
- scripts/sudoku_pnp_demand_probe.js: 512/512 exact counts/support and
  all band coefficient keys, capped counts and full support match
  old sweep. Hard fixture 8 line wakes vs 12 full-sweep visits;
  3208 line checks incl horizontal join vs 3849; filter slots 4427
  vs 9688; 6698 additional projection slots, 113 projection zeroes.
  Small campaign 5613 vs 5728 line checks, 25942 vs 44148 filter slots,
  32426 projection slots. Not measured speed improvement.
- scripts/sudoku_pnp_combined_probe.js: all 512 exact terminals and
  support (71 zero / 200 unique / 241 multiple), alternate order/sweep
  coefficient parity; 52 box keys excluded by relative rules, zero
  later semijoin removals on this small campaign. Hard forward 18162
  coefficient attempts (prior 19688), 3046 line checks (prior 3849),
  3125 horizontal products (prior 3307), 25296 final join checks
  unchanged. 7 line wakes, 4010 filter slots, 6078 projection slots;
  734 later semijoin removals. Final boxes 23/19/18/18/30/35/36/441/60;
  final band sizes 136/186/1970. Unique board and exactly 81 support.
  Alternate order/sweep reproduces every retained band coefficient.
These are independent arithmetic campaigns, not compiled Rust receipts;
JS body executed before publication; no exact final-file-byte claim.

Negative control: after ordinary line contraction, the global outside-box
affine syndrome span had rank 49 for each complementary region; it
removed no additional joint keys on the hard fixture. Do not add this
unproductive pass to the default solver. Quadratic closure stalls at
61 free dimensions, and pair consequences do not reduce final join
checks on that fixture. Full-degree character identity is exact but
dense global rank remains high. Do not claim polynomial Boolean
acquisition, P=NP, P!=NP or measured speedup from these observations.

Next P0: compile and test native source; kernel-check via repo wrapper
(scripts/run_agda29_parallel_check.sh) and formalize affine chart/monomial
lowering and finite queue invariant; emit independently replayable
row-combination certificates rather than recomputing the expensive
quadratic step. Compare actual charged acquisition, including refusal,
quadratic word work and queue projections; admit only profitable paths.
Incremental affected-factor subproducts and cross-revision compatible
join invalidation still open. Generalized C1/C2 and H1/H2/S1 stay in
#1548; this is a finite exact consumer, not new payment of universal
complexity obligations. No CI.
