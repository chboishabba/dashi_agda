# DASHI Sudoku native reference engine

**Ownership correction (2026-12-08):** All Sudoku native work belongs in this DASHI formal-and-bridge lane, `experiments/sudoku-native` (package `dashi-sudoku`), not SensibLaw. SLR PR #88 is closed unmerged with zero changed files. Migration commit `15b9dfcf63ef387339fb5d29733e3fe98b8d3f33` preserved all 16 original blob hashes. Historical SLR references below are provenance only, not active dependencies. No sibling game-kernel or SLR integration is planned. No CI. Native and kernel acceptance remain open.


## Non-backtracking coefficient terminal

`solve_transfer` uses deterministic singleton contraction and fixed-layer squarefree coefficient propagation, never speculative fallback. Count, distinct witnesses and full support are carried together, with reverse-order replay. `verify_transfer_support` reconstructs original clues from DSCP tag 6 and rejects speculative branch/legacy band support claims. `TransferSession` retains two verified exact relations per band across revisions; changed local keys recompile. `character_count` is the rank-compressed exact Walsh coefficient/marginal consumer; requires fixed full occupancy degree, rank <=20 and checked i128 arithmetic. Refusal yields no result. It does not produce a multiple-witness wire. Runner includes both and cold/warm session costs. Independent JS controls: 512 exact transfer count/support comparisons, 126/128 paid exact direct-character comparisons, hard 9x9 unique/81 support via transfer; hard direct rank 97 refuses. All native tests and cache measurements source-written only. See [new controlling P0](https://github.com/chboishabba/dashi_agda/blob/agent/dashi-sudoku-exact-cover-20261208/Docs/roadmaps/SudokuNonBacktrackingTransferP0.md). No speed or uniform polynomial result.


## Whole-system controlling P0

See [dashi_agda #1583 whole geometry roadmap](https://github.com/chboishabba/dashi_agda/blob/agent/dashi-sudoku-exact-cover-20261208/Docs/roadmaps/SudokuWholeGeometryP0.md).

`solve_certified` produces an exact capped-count proof DAG with disjoint component products, exact residual memo and conditional certificate nodes. `solve_certified_banded` adds one bounded whole-band table attempt before fine branching, with exact boundary complement join and independent cell-enumeration replay. `Proof::encode` / `decode` use DSCP v1; `verify_proof` reconstructs original clues, checks inverse incidence and recomputes terminal/witnesses. Refusal yields no proof. Order <=4; band <=3; explicit proof/recursion/wire/table caps, not full memory accounting. `certified::band::analyze_support` separately computes all supported candidates by productive-key reopening; a saturated count of 2 is not a support receipt. `conditional::literal_farkas` normalizes a real simplex dual to exact integer LP witness. Earlier spectral modes remain independent comparators; Hall/modular/box prune trace variants still open.

Local acceptance entry (source-written, not executed here): `cargo test --offline --release --manifest-path experiments/sudoku-native/Cargo.toml` and `cargo run --offline --release --manifest-path experiments/sudoku-native/Cargo.toml --bin sudoku-p0 -- 3`. Runner charges wall time of solve and separately encode/decode/replay; full hardware/peak-memory/ external Tdoku, fastdoku, DLX, SAT/LRAT comparisons outstanding. Native/Agda unavailable. Independent byte-matched Python controls: 512 count cases and 512 all-support cases passed; hard band tables 136/250/6582 keys, one join, unique board. Direct search on same hard fixture used 1378 residual visits versus 40719 local band visits +34000 joins, so no speed claim. Actual cap-two collision fixture 1003200000000000. SLR #89 game kernel remains existential; authoritative Sudoku counting is this crate, integrate after branch convergence.


Owner: Johl Brown / DASHI. Ordinary exact-cover search is prior art (Knuth,
Algorithm X, Dancing Links, 2000); the DASHI contribution is the proposed
consumer-indexed residual/reopening and costed collective-contraction extension,
not the invention of exact-cover or minimum-support branching.

## Build / acceptance
From repository root: `cargo test --offline --locked --manifest-path experiments/sudoku-native/Cargo.toml`.
This crate is intentionally an isolated dependency-free workspace for local
acceptance; no ITIR/Python semantics, CI changes, or existing SLR service edits.
Rust 1.78+ is needed. No native compilation receipt exists yet.

Public entry points: solve(order, clues, node_budget), verify(order, clues, board).
Order is box width; side = order². Input 0 denotes blank; digits are 1..side.
The explicit implementation cap is order 9, not an asymptotic theorem.
Search returns up to two verified boards and cumulative work metrics.
Unique and Unsatisfiable require exhaustive search (or contradictory clues);
Multiple requires two distinct boards; BudgetExhausted is not a decision.

## P0 roadmap (proof leads development leads run)
- S0 source-written: four-fibre topology, exact bitset candidate removal,
  support counts, reversible journal, deterministic minimum-support branch.
- S1 source-written: independent board witness receiver; 288-board 4x4 oracle
  comparison over 256 clue sets; 9x9, 16x16, conflict, budget, rollback tests.
- S2 open: local Rust execution, independent Agda kernel acceptance and
  implementation-to-formal incidence/index/transition correspondence.
- S3 open: stronger joint contraction (matching/Hall sets, alternating paths,
  certified multi-fibre exclusion); use current state as authoritative.
- S4 open: costed native observer selection and checkpoint/reopening certificate
  replay; node budget is not a wall-time or instruction budget. Counters do not
  include allocation, initialization, verification, or all machine work.
- S5 open: proof-producing search failure/uniqueness replay and independent
  DLX / SAT / bitset solver comparators; benchmark generalized orders, report
  full acquisition, rejected branches, memory, restoration, wall clock.
- S6 open: consumer-relative quotient sufficiency; compare binary and ternary
  indexing, spectral proposals checked by exact witnesses, adversarial
  interacting cores. No uniform polynomial acquisition or P/NP claim.

Formal source: chboishabba/dashi_agda branch
agent/dashi-sudoku-exact-cover-20261208. P vs NP controlling PR #1548.
The native reference is ordinary exact cover; improved collective contraction
must beat that baseline with all costs charged. No GPU requirement.


## Collective and joint contraction extension

- `solve`: original exact-cover baseline.
- `solve_hall`: checked all-different matching support filtering in dirty units.
- `solve_joint`: Hall plus directed support inclusion between any uncovered
  fibres. All three share the same search, statuses, node budget, and verifier.

Hall producer uses u128 adjacency (up to 81 digits), augmenting paths and
bitset transitive reachability. Every cut is checked against the original
unit graph by neighbourhood union/cardinality; cut deletions use the same
trail as ordinary conflicts. Cuts are checked internally but not serialized
in Report; independent terminal contradiction/uniqueness replay remains open.
Joint propagation intersects the four incidences of surviving q-candidates.
Rollback dirties restored units and reverse incident fibre neighbourhoods,
not the complete observer cache; sorting/deduplication work is not yet
fully counted. The metrics distinguish candidate scans, matching edges,
reach steps, certificate row scans, joint removal and reopening activity.

Native tests source-written: all 65536 4x4 unit graphs compared to the
permutation oracle; sparse digit 80; Hall and locked-candidate rollback;
256 clue-set cases compared across all three modes.
Independent arithmetic controls executed in dashi_agda #1583 (65536 graph
and 1024 mask cases); those are not Rust execution or performance receipts.

Remaining P0: execute Rust tests; complete formal/native live+fixed relation;
independent replayable certificates; test generalized hard puzzle families;
compare total cost and memory against the reference modes and external
DLX/SAT; multi-unit separator certificates. No polynomial global solver
claim and no benchmark speedup claim.


## Exact spectral/energy and cross-unit separator extension

- `spectral_dimensions(order)`: five multiplicities of A^T A at
  eigenvalues 0, side, 2*side, 3*side, 4*side.
- `spectral_energy(order, boolean_candidates)`: integer-scaled five-band
  energies of side*x-1; exact Parseval reconstruction, no FFT roundoff.
  Reference uses explicit marginal sweeps, not optimized shared Fourier
  execution. Marginal visits are recorded; no runtime superiority claim.
- `solve_separator`: joint closure plus fixed-digit row/column matching
  (arbitrary fish sizes), same certified Hall receiver and undo journal.
  Digit slices dirtied on any affected candidate deletion or restoration.
  Tests compare all four modes and plant a 9x9 X-wing with 14 removals.
  Test source is not a native execution receipt.

The raw scalar energy decreases by exactly 4 on every compatible
selection. Five-band masses alone cannot identify a valid completion.
The next producer must consume masked nullspace/phase and Boolean support
constraints, not promote spectral energy ranking into a decision rule.
See dashi_agda PR #1583, Docs/roadmaps/SudokuSpectralEnergy.md, for
the analytic derivation and independent executed controls.


## Masked affine and exact phase cut

`solve_spectral(order, clues, node_budget, field_budget)` enables bounded
F3/F2 affine acquisition after existing separator closure, with original
weight certificates, Boolean prefix/suffix residue exclusions, and
independent replay. A field-budget stop falls back to the reference
search, not UNSAT. The allowance covers dense matrix initialization,
pivot probes, row slots and seed-transport scans; it does not yet cover
all allocation, residue DP, validation/replay, or wall-time costs.
Hard matrix cap 4,000,000 byte entries. Retain up to 32 original row
seeds, rederive each conclusion against the current mask. This is
seed reuse, not dynamic matrix factorization.

`masked::analyze_masked`, `verify_masked`, `transport_masked`,
`masked_real_bound` and Certificate encode/decode expose a standalone
residual receiver. Replay requires the exact authoritative masks;
full clue-to-terminal trace is not yet serialized. Real dual bounds
require a separate exact signed integer annihilation check, not merely
a modular zero.

`phase::ternary_forward`, `ternary_zero_residual`,
`ternary_inverse_boolean`, `verify_ternary_solution`, and
`ternary_toggle` expose exact Z[omega] character phases and relative
toggle. Standard 9x9 only for this exact C3^6 receiver; generalized
spectral-energy and affine APIs retain the prior order cap.
The exact phase receiver is not yet a phase-driven search algorithm.
No implied speedup, real-dual completeness, or P/NP result.

Independent local arithmetic probes in dashi_agda #1583 executed 512
masks and 65536 combined modular rows plus 4088 seed reopening checks;
exact phase roundtrip/direct/relative checks 32/160/192. Native Rust
tests source-written only (including zero-budget comparator, wire
tamper, and phase countercontrols); no compiler or CI execution here.


## Constructive spectral projector

`projection::project_masked` derives the exact affine correction from
11 marginal terms and integer row weights. Fixed-point clipping is
only a proposal method; `verify_box` independently checks all signed
interval deductions on authoritative masks. `box_energy_bound` returns
gap and squared weight norm for a strict bound gap²/norm² over [0,1]^R,
not over unrestricted real vectors. General order 1..4 in this reference.
`construct_projected` performs certified contraction without branching
and reports Witness, Contradiction or Unresolved (not uniqueness).
`solve_projected` inserts this acquisition before modular acquisition
at unresolved nodes and orders exhaustive alternatives without discarding
any unsupported by an exact certificate. Both have cumulative projection
round budgets. Work metrics count marginal/correction/interval/proposal
visits; allocation, index decoding, snapshot and all machine work not
fully charged. No speed claim. Current projection reconstructs each
iteration, not an incremental factorization.

Independent local NumPy controls: 24 projector checks, 512 masked/fixed
4x4 cases (139 contradiction, 300 contraction, 16 witnesses, 57 unresolved);
classic 9x9 branch-free witness (batched 611 rounds, one deduction at a
time 988 rounds); hard control unresolved after 64 rounds. These are
independent algorithm controls, not execution of the native source.
Rust/Agda remain unexecuted here. See dashi_agda #1583 roadmap.


## Conditional nonlinear acquisition

`conditional::analyze_literal` accepts an authoritative residual mask,
one Boolean endpoint and a bounded dual-round allowance. It closes
singleton fibres on a private mask and returns a replayable literal
certificate (empty fibre or signed cell-simplex dual), or None.
`conditional::verify_literal` replays every forced selection and checks
the final inequality against original incidences; it does not trust
the producer's proposed maximizing assignment. No floating point.
`solve_conditioned` adds this to existing exhaustive search, with
singleton-only pass before the bounded dual pass and cumulative
trial+round allowance. Order 1..4 in this extension; zero allowance
preserves the existing comparator. The allowance is not a complete
machine clock; snapshots, allocation, support scans and receiver work
must be included in measured cost. Native tests include hard literal
613, tampering and 4x4 comparison. Full certificate wire/trace and
native compiler execution remain open. No end-to-end speedup claimed.

Independent Python control: 2048 literal tests over 128 4x4 masks;
1154 singleton refutations, 894 unresolved, no extra duals. Hard
9x9 after singleton closure: exact 11/12 fractional witness at r8c6
digit2; conditional positive-literal dual after 803 rounds, gap 6.
See dashi_agda #1583 for the proof and independent controls.

## Regional two-interface terminal

`solve_regional` compiles exact box relations with joint row-digit and column-digit masks, filters via alternating exact line complement joins, then performs the existing whole-board count/support join. Cell-first production is replayed by digit-first transfer; `selected_box_coefficient` directly reconstructs a requested joint key (coefficient zero or one), relative to the deterministic singleton prefix. DSCP tag 7 carries the regional terminal and `verify_transfer_support` recomputes it. `RegionalSession` keeps two exact unfiltered box relations per box for revision/rollback, with fresh global filtering. Changed boxes rebuild. The runner includes regional cold/warm and proof replay timings. Independent BigInt controls: 512/512 count and support; 8,676 small-board and 1,555 hard-fixture joint keys decoded exactly. Hard fixture 19,688 forward box transitions, 841 excluded keys, 3,849 line checks, 3,307 horizontal products, 25,296 final join checks; no native speed claim. Native and kernel acceptance remain unpaid; see controlling Agda roadmap.

`solve_interface` performs capacity-constrained one-axis key acquisition, exact row/column line joins, then direct reconstruction of surviving joint pairs. Reuses the regional proof and replay. No dependency on SensibLaw. Local commands use `cargo test --offline --release --manifest-path experiments/sudoku-native/Cargo.toml`. Native acceptance pending.

## PNP row-span and reverse demand

`solve_quadratic_regional` contracts exact Boolean parity and conflict-product rows in an affine chart; the final quadratic row span supplies additional non-incidence exclusions and relative implications checked on original box keys. DSCP tag 8 recomputes the contraction and rules before the existing full-support replay. Regional production now uses a projected-key multiplicity reverse-demand queue, with old full sweeps retained in replay. Independent combined 512-case count/support controls and hard fixture passed; no Rust or Agda acceptance or measured speed claim. See the controlling roadmap for pinned PNP sources, operation counts, negative controls and remaining gates.
