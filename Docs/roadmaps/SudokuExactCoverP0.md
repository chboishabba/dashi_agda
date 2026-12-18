# DASHI Sudoku exact-cover P0

**Ownership correction (2026-12-08):** All Sudoku native work belongs in this DASHI formal-and-bridge lane, `experiments/sudoku-native` (package `dashi-sudoku`), not SensibLaw. SLR PR #88 is closed unmerged with zero changed files. Migration commit `15b9dfcf63ef387339fb5d29733e3fe98b8d3f33` preserved all 16 original blob hashes. Historical SLR references below are provenance only, not active dependencies. No sibling game-kernel or SLR integration is planned. No CI. Native and kernel acceptance remain open.


**Controlling superseding P0 (2026-12-08):** [SudokuWholeGeometryP0.md](SudokuWholeGeometryP0.md). Exact joint band-boundary join, capped-count proof DAG, all-support reopening, real LP normalization and independently executed byte-matched controls now control the remaining work. Historical tables below are retained as history, not the current frontier.


Owner: Johl Brown / DASHI. Ordinary Sudoku, exact cover and Algorithm X are
prior art (Donald Knuth, Dancing Links, 2000); generalized Sudoku complexity
is established by Yato and Seta. No priority claim for those results.

## Actual mathematical object

For box order n, coordinate = Fin n × Fin n; candidate = row × column × digit.
The four constraint families are cell, row-digit, column-digit and box-digit.
Each candidate has exactly the four typed incidences in SudokuIndexedCarrier.
For n=3, the carrier is six ternary coordinates; base-2 and base-3 encodings
are representations of the same candidate, not different Sudoku semantics.
For side m=n², there are m³ candidates, 4m² constraints and 4m³ incidences.

Given a Boolean candidate selection x and the integer incidence A, Ax=1
is exactly the one-per-fibre condition. Signed residual is Ax−1. This is
distinct from live support cardinality after fixing selections: a covered
constraint is not an uncovered zero-support contradiction.

## Written proofs (not kernel-accepted)
- Empty support contradiction; singleton forced selection.
- Shared-fibre exclusion by exact-cover uniqueness.
- Exhaustive candidate branch witness.
- Forward/backward fixed-candidate extension: no discarded completions.
- Literal equal-count / distinct-identity witness reuses
  ConsumerDescentMinimalObserverExact and ConsumerFibreRepairExact.
- Concrete radix-indexed incidence and existence/uniqueness of each cell digit.

## Open obligations / P0 acceptance order
1. Kernel check both modules; prove numeric flattening and inverse indexing,
   four-incidence enumeration and complete board↔exact-cover correspondence.
2. Prove native live-mask/covered/support/selected/trail invariant and exact
   checkpoint restoration; couple each actual transition to the formal relation.
3. Add matching-based joint constraints and Hall-deficiency/edge-exclusion
   certificates; prove the collective receiver before native acceleration.
4. Compare consumer-relative quotients, binary/ternary observers and spectral
   acquisition with exact witness admission. Count-only is not sufficient.
5. Fully charge initialization, acquisition, elimination, branching, reopening,
   verification, storage and machine execution; compare DLX and SAT baselines.
6. Only generalized families and a uniform total-cost theorem could bear on
   PR #1548 (C1/C2/H1). Fixed 9×9 success cannot settle P versus NP.

Native counterpart: chboishabba/slr branch agent/dashi-sudoku-native-20261208.
No Rust or Agda execution, no CI, no theorem promotion.


## Collective/joint contraction cut (2026-12-08)

Source-written:
- SudokuHallContraction: finite deficiency and tight-set outside exclusion;
  derive the injection from the completion's all-different assignment and
  enumerated membership in a neighbourhood. Concrete native mask→enumeration
  correspondence remains open.
- SudokuExactCoverContraction.includedFibreExcludesOutside: if support(q)
  is nonempty and included in support(p), any p-only candidate is excluded.
  This includes box-line locked candidates and general exact-cover incidences.
- Native SLR #88: balanced matching producer, checked Hall cuts, bitset
  alternating reachability, dirty units, four-incidence intersection,
  common rollback journal, reverse destination neighbourhood reopening.
  Three separate modes retain baseline, Hall-only and combined comparators.

Independent local arithmetic controls actually executed this turn:
- 331776 row-permutation boards, 288 valid, exact incidence equivalence.
- 65536 bipartite 4x4 graphs: 37823 feasible, 27713 deficient, 30380
  feasible graphs contracted, 89088 unsupported edges removed; exact
  agreement with all perfect matching supports.
- 1024 seeded arbitrary candidate masks over all 288 Sudoku completions:
  690 feasible, 334 infeasible, 917 productive, 17818 removed.
  No completion set changed; reverse neighbourhood coverage checked on
  each productive inclusion. These are not real puzzle performance data.

Mathematical proof of alternating characterization: given a perfect
matching M, an edge i→M(j) extends to a perfect matching iff i=j or j can
reach i in the directed cell graph. A cycle rotates M; any alternative
perfect matching decomposes relative to M into cycles. If j cannot reach
i, the set reachable from j is closed and its neighbourhood is exactly
its matched digits, giving a tight Hall exclusion certificate. On failed
augmentation, reached digits have distinct matched predecessors and the
unmatched root adds one extra cell. Thus the receiver needs only a
verified cardinality cut, not trust in the matching producer.

Reverse reopening: a restored candidate dirties each incident fibre p.
Any nonempty unchanged q with support(q) included in support(p) has a
live candidate in p incident to q. Enumerating these incident q therefore
reopens every relevant predecessor; changed q are directly dirtied.
Native sorting, allocations, mask-to-proof transfer, and exact transition
simulation are still separate acceptance/cost obligations.

Formal state mapping must use Allowed = native live candidates UNION
already selected candidates; the live bitset alone omits fixed selections.
The zero-support rule only applies to uncovered constraints.
No global sufficiency claim: unit matchability and inclusion closure can
leave interacting cores without a global completion. Next: multi-unit
separator/joint matching cuts, independent serialized certificate replay,
native test execution, then real DLX/SAT and bitset performance comparisons.


## Spectral/energy whole cut (2026-12-08)

See [SudokuSpectralEnergy.md](SudokuSpectralEnergy.md). Full-carrier Gram
spectrum and integer Parseval/Möbius reconstruction mathematically derived;
36 independent local exact integer comparisons passed, direct numerical
eigenvalue comparisons for 4x4 and 9x9 passed. Native spectral API written.
Source-written Agda zero-energy receiver and multiplicity fixtures.
Scalar energy is flat on compatible partial selections, and all complete
valid boards have the same five-band masses. Clue masks compress the
operator; no shared eigenbasis on the masked carrier is assumed.
Fixed-digit row/column separator now reuses the Hall receiver across all
rows and columns, preserving box correlations in the shared trail.
Next exact acquisition: masked left-nullspace certificates, full phase/
kernel-coordinate constraints, row-box/column-box matching transport,
then genuinely joint separator certificates. Rust/Agda unavailable.
Earlier arithmetic counts independently reproduced in this turn.


## Masked spectral acquisition
See SudokuSpectralEnergy.md for the exact affine and C3^6 phase cut.
New: masked F2/F3 original-weight certificates, Boolean residue receiver,
centered integer dual admission, standalone wire, bounded seed reopening,
exact Eisenstein character forward/inverse and relative toggle receiver.
Independent local controls executed; Rust/Agda toolchains unavailable.
Remaining: actual native/kernel acceptance, full trace replay, sparse
incremental elimination, actual phase-driven acquisition/search producer,
real dual completeness, stronger joint separator, fully charged comparisons.


## Constructive spectral projection
See SudokuSpectralEnergy.md: exact commuting-projector reduction to
11 marginal terms, original-row signed box certificates and positive
box-constrained real-energy bound. Native branch-free construction and
exhaustive score-ordered fallback source-written; 512 fixed/live mask
controls and 24 exact projector checks executed independently, classic
9x9 recovered without branching, hard control unresolved. Remaining
incremental shared projection, stronger phase compatibility, full proof
and native acceptance, full certificate replay and costed comparison.


## Nonlinear conditional moment extension
See SudokuSpectralEnergy.md for the conditional Boolean moment identity,
one-hot product-simplex support bound, integer marginal-innovation
dual producer and finite-margin convergence proof. Formal receiver
source-written, Rust conditioned acquisition/replay source-written.
Actual independent 2048 literal oracle checks and hard 9x9 certificate
executed; 4x4 dual added no deductions beyond singleton refutations.
The hard residual permits a candidate at exact 11/12 fractional
occupancy but excludes Boolean 1 via a strict signed dual. Remaining
native/kernel acceptance, full trace wire, joint phase/moment transport,
incremental acquisition and fully charged comparisons.
