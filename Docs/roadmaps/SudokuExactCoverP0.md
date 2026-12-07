# DASHI Sudoku exact-cover P0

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
