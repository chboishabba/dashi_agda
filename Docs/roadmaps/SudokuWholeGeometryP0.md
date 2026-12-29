# DASHI Sudoku whole-geometry P0 — controlling reverse-solve cut (2026-12-08)

**Ownership correction (2026-12-08):** All Sudoku native work belongs in this DASHI formal-and-bridge lane, `experiments/sudoku-native` (package `dashi-sudoku`), not SensibLaw. SLR PR #88 is closed unmerged with zero changed files. Migration commit `15b9dfcf63ef387339fb5d29733e3fe98b8d3f33` preserved all 16 original blob hashes. Historical SLR references below are provenance only, not active dependencies. No sibling game-kernel or SLR integration is planned. No CI. Native and kernel acceptance remain open.


**New controlling extension:** [SudokuNonBacktrackingTransferP0.md](SudokuNonBacktrackingTransferP0.md). Fixed-layer squarefree transfer replaces interior completion enumeration, with exact all-support coefficient payload, reverse replay and retained band relations. Full-degree parity corrects the old XOR warning; rank-compressed direct character evaluation is a separate low-rank consumer. See new executed controls and explicit resource bounds.


This supersedes the incremental remaining-P0 tables in SudokuExactCoverP0
and SudokuSpectralEnergy. Preserve their proof sources and receipts; do not
restart the architecture or promote uncompiled sources. Work backwards
from the actual native consumers: one witness, zero/one/many completions,
all supported candidates, replay from original clues, and costed acquisition.
Uniform polynomial generalized Boolean acquisition is a distinct Clay
obligation, not a product release requirement.

## 1. Source-first inventory and ownership

Read default-branch bodies: DASHI/Core/CoarseFineRelativeFibreExact.agda
(CoarseFineReopening, reopenExact, coarseAndRelativeFineDetermineState);
ConsumerIndexedUntanglingTowerExact (encode/decode, towerRoundTrip,
ConsumerTerminal); ConsumerFibreRepairExact (witness separation necessary,
not sufficient); ConsumerDescentMinimalObserverExact (FactorsThrough,
ConsumerSufficient); ProjectionFibre (projection preimage, not native
acquisition); IbrahimFiniteTraceCheckerWeldExact (explicit checked path
and semantic receiver, not a parser correctness theorem).
Existing original Sudoku #1583 owns incidence and contractions.
DASHI Agda PR #1583 owns the standalone native Sudoku experimental engine. No duplicate engine
in ITIR, dashiCORE or the game kernel.

Sibling source audit, no branch merges:
- dashi_agda #1291 e637a9a2725d54ae538f9cc8be342d12a4db8d17:
  indexed residual cube roadmap, signed/zero residual and explicit
  source/restriction/transport obligations. Consume exact boundary
  signature + conditioned interior, not identification of unrelated
  physical axes.
- #1548 4f10d8320db18b5b484b997f262c918311779a9a:
  ordinary-machine and semantic coverage C1/C2/H1/H2/S1 programme.
  Sudoku is a concrete acquisition consumer; no new proof of P vs NP.
- #1576 723c632ef195246907b1ed9fb4d1ed90f606ff7c:
  extension-aware character compiler; selected output and CRT/rechart
  owners. Still needs native compiler parity; no free FFT.
- #1561 245f1c580717af7a6a2122aef5a270926832af57:
  actual FiniteCoordinateLPDualGapExact, FiniteLPCertificateAlternativesExact,
  DistinctVariableSATExact bodies inspected. LP gap and infeasibleSound
  already written; distinct-label Boolean decision already written.
  These three files were NOT found on default branch, so retain pinned
  dependency, do not import absent modules or silently copy new owners.
- SLR #89 a39e524a751e26ececee389f1407ea4e4b382439:
  crates/sl-game-kernel/src/sudoku.rs is existential max game,
  not a uniqueness consumer. memo.rs exact value key, dag.rs action
  key and resource caps, counts.rs persistent dictionary. These are
  sibling-only, not yet shared dependencies. #1584 is formal game
  counterpart. Once both converge, adapter should call sl-sudoku's
  certified terminal; reuse only domain-neutral concepts, never add a dependency on SensibLaw or fork the Sudoku solver. No sibling write/merge made here.

## 2. Exact whole geometry, not marginal approximation

A candidate is (rh,rl,ch,cl,dh,dl). Region owner is rh. Cell,
row-digit and box-digit constraints have that same owner; column-digit
constraints alone cross bands. SudokuBandBoundaryJoin.agda defines
the literal kindOf/bandOf/internalOwner, restrict, restrictedBoundary,
assembleCovers/assembleUnique/assemble, and productiveInterior using
the ORIGINAL ExactCover record. Restriction/reconstruction is pointwise,
so no function extensionality axiom is needed. capPlus/capTimes give
the exact 0/1/2 counting arithmetic. General finite table enumeration
and native address/mask correspondence still need kernel acceptance.

Let T_b(S) count local exact covers in band b using exactly boundary
column-digit occupancy S (and at most one of each boundary coordinate).
For target remaining boundary B, global count is the coefficient
  [t^B] product_b (sum_S T_b(S) t^S)
in the squarefree algebra t_i^2=0.
Equivalently sum over pairwise-disjoint masks S_b with union B of
product_b T_b(S_b). Necessity follows by restriction of a global cover.
Sufficiency follows because interior constraints belong to precisely
one band and the boundary masks occupy each remaining boundary fibre
once. Disjoint local completions have disjoint candidate sets; their
union is unique, so this is a bijection, not only an existence bound.
Capping counts at 2 commutes with finite nonnegative addition and
multiplication; keep two DISTINCT local witnesses when saturated.
For three bands, sort by table size, test pairs from smallest two,
look up the unique complementary third key. For two bands, direct
complement lookup. This is exact sparse squarefree convolution. Plain
XOR convolution without disjointness aliases double occupancy; ordinary
Fourier phase energy alone cannot enforce it.

Full support is a different consumer. A key is productive iff it
participates in at least one global disjoint complementary join.
For any local completion with that key, independently choose compatible
other-band interiors from the productive tuple. Their union is a
global completion by assembly. Conversely every global completion
restricts to productive keys. Hence union all candidate supports of
ALL local interiors over productive keys, plus the fixed prefix iff
at least one completion exists. If a key has exact count 1, the retained
witness is sufficient; if count capped at 2, reopen all its interiors
or retain their full support. The first two witnesses are not a support
certificate. Native analyze_support performs the selective reopening;
prune a partial local mask only if no requested productive mask contains
it. This is the concrete coarse-solve-whole then fine weld.

## 3. Proof-producing complete terminal

DASHI Agda experiments/sudoku-native/src/certified.rs and certified/band.rs source implement:
- original topology, explicit inverse incidence check, independent
  clue-root and receiver selection reconstruction;
- branch on an uncovered constraint, all live incident candidates form
  disjoint exhaustive branches (reuse existing exhaustiveBranch);
- disconnected live incidence components form a product. Receiver
  independently checks disjoint constraint partition and absence of
  crossing candidate, rather than trusting producer BFS. A zero factor
  certifies zero even without enumerating other components. Saturated
  two branch witnesses permit early stop; zero/one requires all branches;
- exact residual memo key (live + uncovered masks), not support counts,
  spectrum, hash-only identity or selected-history identity. The
  retained suffix depends only on that exact residual, and original
  fixed prefix is reattached at the root;
- conditional contraction carries actual LiteralCertificate, not
  failed hypothesis search. Replay forced singleton trace and signed
  final bound before opposite endpoint admission;
- optional band table node before fine branching. Receiver enumerates
  one candidate per local cell instead of producer's minimum-support
  exact-cover fibre and validates every original boundary key/capped
  count and retained witness; does not trust omitted keys;
- DSCP v1 wire: exact lengths, earlier child IDs, original coordinates,
  signed weights and local boundary witnesses, bounded parsing,
  no trailing bytes, no trusted serialized status. Root replay derives
  zero/one/many plus original verified boards. Reject differing residuals
  on DAG reuse. No proof on budget refusal. Conflicting clues have the
  special independently reconstructed empty DAG.
- bounded source caps (order <=4, band <=3, depth <=512, conditional
  acquisition only depth <128, proof nodes <=32768 including emission,
  wire <=64 MiB, retained boundary witness cap 100000); separate visit,
  band, conditional budgets. These are engineering refusal boundaries,
  not total mathematical decision or complete memory accounting.
- src/bin/sudoku-p0.rs compares all existing native modes + certified
  and banded, verifies witnesses and terminal agreement, times solving,
  wire encoding, decoding and replay separately. No CI or external runs.

Critical remaining semantic acceptance: finite induction on the native
residual rank / exact-cover row transition, kernel proof of cap-count
branch/product and mask table completeness, wire parser relation,
proof-mode integration of Hall, modular and projection certificates.
Current certified engine includes conditional and exact band paths,
not yet those three pruning producers; other modes remain comparators.
The checked table receiver recomputes local enumeration; it is not
a succinct proof of table completeness. Do not call it cheaper by fiat.

## 4. Real dual margin: stop trying to prove a universal perceptron margin

The previous claim that uniform perceptron margin is the next controlling
mathematical target was overly restrictive. Use the existing LP receiver.
For uncovered cells, a_i=(A_R^T w)_i, h_q=max_{i in U_q} a_i.
If beta=w^T b>sum h_q, subtract h_q from each original uncovered cell
row weight. Then w' has A_R^T w'<=0 and w'^T b=beta-sum h_q>0.
Every feasible nonnegative y gives w'^T b=w'^T A_R y<=0, contradiction.
Conversely a strict Farkas witness gives a simplex bound since all
a_i<=0. A_R y=b,y>=0 already bounds every y_i<=1 via its cell fibre.
This is literal same-source LP/Farkas normalization, no new duality.
Native Sudoku conditional::literal_farkas and verify_farkas implement signed
i128 checked receiver; replays original conditional trace first.
Pinned #1561 InfeasibleCertificate uses opposite sign and inequalities;
adapter: split equality A_R y=b into +/- inequalities and choose
nonnegative multipliers by positive/negative parts of -w'.
No new LP owner until dependency convergence.

For infeasible rational relaxation, normalize a Farkas witness to
b^T w>=1. Represent w=w+ - w- with nonnegative split coordinates.
The system of inequalities has coefficients in {-1,0,1} and RHS 0/1.
Minimize sum of split coordinates; nonempty bounded sublevel sets
give a vertex optimum. At a vertex select independent active rows,
solve by Cramer's rule. With dimension 2r, Hadamard bounds determinants
by (sqrt(2r))^(2r), so each numerator/denominator has O(r log r) bits.
Clear denominator for an integer witness of polynomial bit length.
Standard polynomial-bit rational LP can acquire such a witness, without
a uniform inverse-polynomial normalized geometric margin. This closes
the mathematical need for that margin on the REAL relaxation, not the
native LP producer nor nonlinear Boolean completeness. The bounded
integer innovation loop remains a heuristic producer with finite-margin
proof; it may take very many rounds. Do not require uniform margin to
complete the Sudoku product.

Generalized Sudoku and another-solution search are NP/ASP-complete
(Yato/Seta 2003). All-real relaxations may survive at every tested
literal while the Boolean problem fails. The exact boundary join and
fallback are complete at finite unbounded resources; interface growth
can be exponential. A uniform polynomial acquisition theorem would
require a new decisive C1/C2 result with fully charged machine cost.
Neither finite order 3 nor bounded native order demonstrates that.

## 5. Executed evidence and negative controls

Actually executed in local container this turn, not a reconstructed
claim of previous runs:
- scripts/sudoku_whole_geometry_probe.py, blob
  e49a7e84fafb4b9e35b48050734076fe8b6585e4, confirmed identical GitHub
  blob to locally executed bytes. 512 4x4 clue cases against all 288
  boards: 75 zero, 182 unique, 255 multiple; 41673 producer visits,
  44794 independent cell receiver visits, 2791 join checks.
- Hard 9x9: 24 fixed, 216 live; band visits 764/1265/38690,
  independent cell visits 7394/8015/82308, exact keys 136/250/6582,
  capped retained witnesses 150/264/8860. All table key counts
  matched independently; 34000 pair checks, one productive triple,
  one complete solution. Solution:
  162857493534129678789643521475312986913586742628794135356478219241935867897261354.
- scripts/sudoku_geometry_support_probe.py, blob
  a0d0e6732f464fa2d629d0fac9839d91cfa1a25a, confirmed identical GitHub
  blob. 512 full-support comparisons passed, 6 real cap-two local
  payload failures with 8 missing candidates if no reopening;
  5582 productive keys, 2791 join checks, 41409 reopening visits,
  412049 signature comparisons. Actual collision seed53,
  clues 1003200000000000: 30 supported, naive 29, missing candidate59.
  Hard support exactly 81, 3 productive keys, no saturated key reopening.
- Direct exact-cover MRV after same singleton prefix: hard unique in
  1378 residual visits. Band proof producer 40719 local visits +34000
  joins plus 97717 independent cell replay visits. Therefore band
  geometry is NOT a demonstrated speedup. Coarse acquisition must be
  admitted by measured cost; fine fallback remains.
- Independent JS arithmetic in tool session reproduced hard conditional
  613: same trace [605,74,209,433,34], 171 live, 803 rounds, gap 6,
  norm 35322. Normalized Farkas gap 6, max adjoint 0, min -121,
  norm 60836. No new exact committed-byte JS receipt claimed.
- Local Python recomputed eleven projector terms and multiplicities
  [24,23,11,5,1], [480,188,48,12,1], [3240,711,123,21,1];
  empty-cell signed projection contradiction on first round.
Rust and Agda compilers are absent here. No native or kernel acceptance.
Earlier reported probes not all rerun: retain them as prior claimed
results, not new acceptance receipts.

## 6. P0 dependency matrix — exact remaining work

P0.0 native carrier / root: indexed incidence body and inverse arithmetic
source-written. Need formal Fin flatten/unflatten including box address,
distinct fibre IDs and native live+fixed/covered simulation; run all
original golden checks. Not a new incidence theory.

P0.1 whole-boundary exactness: actual band proof and native table
producer/receiver source-written, byte-matched local controls executed.
Remaining formal finite enumeration completeness, precise cap count and
Boolean occupancy witness bridge. Extend beyond order3 with dynamic
boundary words and general sparse disjoint join, not a new global
geometry. Arbitrary separators require explicitly checked ownership,
crossing incidence and exact joint interface; existing cube/relative
reopening owner is sufficient, no new conditional inverse theorem.

P0.2 support: actual cap-two defect found and repaired. Need kernel
native productive-mask transport and independent support receipt,
random mask/selected-state native oracle tests. For incremental
acquisition, retain per-band authoritative local candidate mask and
covered internal/column bits, table dependency key, reverse productive
key map; when a candidate changes, invalidate only affected band table
and update compatible join factors; on rollback retain immutable old
table keyed by exact residual (not count). Budget for key comparisons,
stored bytes, invalidation and recomputation. Full support remains a
separate consumer. No current dynamic table factorization claimed.

P0.3 proof terminal: DAG and wire source implemented; exact independent
clue and branch receiver source implemented. Need compile/test malformed
wire, duplicate children, missed branches, cross-cut, stale residual and
certificate tampering; full Agda induction and checked wire lowering.
Proof mode still needs Hall cut / modular / box certificate variants
and replay, and canonical persistent resource ledger from SLR #89
when branches converge. Existing stand-alone receivers supply predicates.
Proof tree completeness vs bounded refusal explicit.

P0.4 LP/phase: exact full projector, Z[omega] transform and Boolean inverse,
masked modular and signed projection, conditional simplex, normalized
Farkas receivers are present. Real LP margin requirement removed.
Exact rational LP producer still open; port/reuse pinned #1561 exact
certificate owner, verify same source before native admission. General
phase-driven global search no longer needed for correctness: exact
squarefree boundary convolution is complete. Optimization via #1576
must preserve disjointness and integer multiplicity, selected outputs,
coefficient bounds and costs. Sparse incremental marginal row updates
remain optional acceleration, not a new terminal theorem.

P0.5 run acceptance: cargo test --offline --release --manifest-path
experiments/sudoku-native/Cargo.toml; cargo run --offline --release --manifest-path
experiments/sudoku-native/Cargo.toml --bin sudoku-p0 -- 3; Agda exact module checks
including SudokuBandBoundaryJoin and prior receivers. No CI, bounded
90s per local child/checkpoint. Toolchains absent here, no ask to run
before source prep; compiler errors must be repaired from actual output.
Native source and formal body acceptance remain distinct.

P0.6 measured selection: compare original baseline, hall/joint,
separator, spectral/projected/conditioned, certified and banded
with same puzzle sets, status (one witness vs count-to-two), identical
inputs and hardware. Include allocations, snapshots, table compilation,
joins, failed acquisitions, proof bytes, replay and peak memory, not
only node counts. Use adaptive admission or skip coarse path when
cost exceeds ordinary branch. External baseline references:
Knuth Algorithm X/DLX (arXiv:cs/0011047);
Regin AAAI 1994 alldifferent filtering;
Tdoku benchmark suite https://github.com/t-dillon/tdoku ;
fastdoku https://github.com/rocketbombs/fastdoku (self-reported newer
comparison, not independently reproduced);
SAT solver with blocking clause / LRAT certificate (Cruz-Filipe et al.,
Efficient Certified RAT Verification, 2017). Structural tractability
Freuder/Dechter, IJCAI 2003 Constraint Satisfaction, Databases, and
Logic; bounded-width join complexity is not a bound on these masks.
Yato/Seta IEICE 2003 DOI 10.1587/e86-a_5_1052. No SOTA speed claim.
Run harness source written; external binary pin, corpus and native
performance execution remain open.

P0.7 generalized complexity (separate Clay lane): prove affordable
joint boundary acquisition or produce explicit growing-interface
counterfamilies; charge ordinary bit costs and complete nonlinear
obstructions. Current exact complete finite method and polynomial-bit
REAL LP do not prove uniform polynomial Boolean acquisition. Feed
counterexamples and paid steps back to #1548 without promoting it.
No more generic observer layers count as payment.

Attribution: classical exact cover, CSP matching, relational join /
treewidth, squarefree/subset convolution, Farkas and perceptron prior art;
DASHI/Johl Brown for the source-specific six-coordinate observer,
coarse/fine and residual integration. Keep original donor ownership.
