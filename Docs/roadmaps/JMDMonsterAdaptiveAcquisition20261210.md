# JMD Monster acquisition — Y443, p-adic, Hyperfabric and Blaze weld (2026-12-10)

Parent: [JMD Vesper finite geometry](JMDVesperFiniteGeometryWeld20261204.md).

Original: James Michael DuPont, [ship.js](https://github.com/meta-introspector/vesper-studio/blob/main/examples/monster/ship.js), exact Git blob 4323d6eaf34799ea915622e0454e85965d5a7596. The fixture is the original ENC data, not a newly claimed Monster character table. The [ants](https://github.com/meta-introspector/vesper-studio/blob/main/examples/monster/3-teams-ants.js) source owns the catalog/coordinate DFA example. Attribution retained; verify source licence before redistribution outside the project.

## Existing owners
- [Y443 presentation](../../DASHI/Moonshine/Y443CoxeterPresentationExact.agda) and [relator trie](../../scripts/check_y443_relator_trie_same_object_gate.py): 80 literal words, 463 letters, 394 nodes including root; not a group normal form.
- [Triadic cylinder](../../DASHI/Codec/TriadicPAdicCylinderExact.agda): low-order projection compatible with refinement, not prime-word valuation or an inverse.
- [Future language](../../DASHI/Core/FutureObservationLanguageQuotientExact.agda) and [projection collision](../../DASHI/Core/CoarseFineFabricCalculusExact.agda): continuation-sensitive sharing and consumer separation.
- [Native endpoint trie](../../DASHI/Mathematics/Complexity/Karp21BinaryNativeEndpointPrefixTrieExact.agda): canonical binary identity keys, not unary magnitude expansion.
- [Blaze #1593](https://github.com/chboishabba/dashi_agda/pull/1593): actual source-state checkpoint and replay boundary; [Clay #1548](https://github.com/chboishabba/dashi_agda/pull/1548): original-source polynomial coverage.
- [Trace weld](../../DASHI/Moonshine/JMDMonsterAcquisitionTraceExact.agda): actual bounded two-coordinate replay projection, commuting square and two canonical collision witnesses.

## Exact block cost

A state consists of the still-unassigned coordinates and the demand fibre. For a fixed order, partition by already-assigned coordinates S. Adding j costs sum over fibres F of max(v[j] for v in F). Each fibre creates one shared j-chain of that length. Distinct previous coordinate tuples cannot have the same prefix at this block boundary. This cost depends on S and j, not the preceding permutation. The shortest path on the subset lattice is exact for globally fixed block orders.

For adaptive block orders, a fibre chooses j locally. All demands take their prescribed j-run, then recurse separately by exponent value k. The recurrence is min_j (max_j(F) + sum_k optimum(F[j=k], S without j)), with empty coordinate set costing zero. The chains share j-edges; subsequent different-k subtries cannot intersect in the prefix tree because their next letters are not j. A constant coordinate can be hoisted: deleting its letters from all words can only identify prefixes, removes at least the common exponent count of edges, and prepending that many letters once restores all words. Deleting the corresponding constant tests preserves the block-policy class. Hoist zero too. Do not identify endpoints with original record IDs; duplicate demands retain individual records.

## Executed data
Original 194 records, 170 distinct exponent vectors; independent 5237, ascending 2487, descending 3287, optimal fixed 2468 (32768 masks, 245760 transitions), adaptive 1777 (35918 memoized nonconstant states, 321430 transitions). All 194 reconstructed adaptive words replay to original vectors. This is unit edge cost, not native time or proof length. The adaptive optimum is over complete-coordinate block policies, not arbitrary interleaved words or graph networks. Worst-case masks exponential in dimension and fibre count; no universal SAT discovery theorem.

[Regression](../../scripts/check_jmd_monster_adaptive_trie.mjs) and [original fixture](../../scripts/fixtures/jmd_monster_prime_exponents.txt). Re-run locally: node scripts/check_jmd_monster_adaptive_trie.mjs. Authoring-runtime JS recurrence and reconstruction executed; exact committed script and Agda kernel acceptance separate.

## Remaining payment
1. Formalize general block decomposition and Bellman minimality in Lean/Agda, with the constant-hoisting injection; kernel accept trace weld.
2. Weld retained record IDs, original signed trace and per-consumer future equivalence to state-level Hyperfabric sharing, not a valuation-only quotient. Explicitly test Y443 noncommuting generators; same alphabet histogram does not imply same group element.
3. Lower finite demand partition + actual acquisition transitions to existing Blaze guarded CFG, count index construction, lookups, branches, replay and allocation on the original source clock. No claimed native runtime or C2 closure.
4. Compare arbitrary interleaved paths and admissible shared DAGs; distinguish scheduling known targets from affordable discovery of unknown SAT witnesses (C1). No complexity-class promotion, no original Vesper evaluator/codec acquisition claimed.

## Reverse common-ancestor growth (additional executed cut)
The adaptive block trie already has 1778 distinct arithmetic states including the root and 1777 edges. Endpoint-only merging of that trie saves nothing. For a different topology, take the coordinatewise minimum of two demands: every common predecessor is bounded by this meet, and the meet reaches either demand using coordinate additions. Greedily merge the pair with maximum meet rank, recursively to root. Expand each hierarchy edge as actual unit steps; choose one predecessor per state and prune to demanded endpoints. The resulting strict-rank arborescence has 1206 edges; all 194 records replay. This is an upper bound, not a global optimum. Greedy optimality is refuted by the 4-bit targets 3,4,6,9 (bit masks), where greedy uses 6 edges and exact enumeration gives 5. Explicit construction comparisons: 818805 pair tests; each scans 15 coordinates. Cost is not a native clock measurement.

Lean companion: [finite block cardinality and attained min-plus Bellman value](https://github.com/chboishabba/dashi_lean4/commit/c19a735e9eeee7defe18cb67e7ea79caaf93e0bb). Source-written, kernel not run. The complete policy-to-tree disjointness/hoisting proof, provenance-sensitive DAG and native Blaze lowering remain open. The existing Y443 same-object gate remains binding.

## Controlling cut: cached discovery, exact regional hierarchy, rank-cut dual (2026-12-10)

[Executable regression and certificate emitter](../../scripts/check_jmd_monster_rank_cut.mjs); [Lean proof bodies](https://github.com/chboishabba/dashi_lean4/commit/1c68b7711270fbeb3d373ba38a1f2f3795fc28be). Existing [Sudoku support/separator owner](SudokuWholeGeometryP0.md) supplies the design pattern, not an imported solver or an asserted complexity transfer. Prior art: W. Shi and C. Su, [The Rectilinear Steiner Arborescence Problem Is NP-Complete](https://doi.org/10.1137/S0097539704371353). The known-terminal unit-grid problem is an instance of that geometry; it is not the original unknown-witness Clay problem.

### Model and invariants
- O: original fixture and record order; R: reach every demanded vector; C: cached live pair frontier and regional subset recurrence; S: immutable nodes, live IDs, rank, provenance; L: nonnegative integer product lattice; P: replayable monotone paths and disjoint rank witnesses; G: exact unit-grid semantics; F: feasible upper minus certified lower. No equivalence of noncommuting words is inferred.
- Precondition: nonempty finite rows of a fixed dimension, nonnegative integer entries. Postcondition: every original row replays exactly, including duplicates and root. Distinct arithmetic states can share acquisition only at this consumer. Every selected nonroot vertex has a unit incoming edge. The optional certificate exposes original-order paths and rank-cut witness indices (indices in stable first-occurrence distinct rows).
- For n distinct rows the old meet evaluations equal n(n²−1)/6. The new immutable live-pair cache evaluates (n−1)² meets, with lexicographic live-pair tie order preserved. Count heap comparisons separately; stale entries are never treated as productive. This is not a native elapsed-time result.
- For each nonempty subset S, m(S) is its coordinatewise meet. F(singleton)=0; F(S)=rank(m(S))+max over nontrivial bipartitions of F(A)+F(S\A). Telescoping gives hierarchy cost sum terminal ranks minus sum branch ranks. Any arborescence can be pruned, suppressed and made binary with zero-length edges (terminals at interior nodes become zero-length leaves); moving each branch to the meet of its descendant terminals preserves ancestor order and cannot increase length, since each binary branch contributes negatively to total length. Conversely every hierarchy expands to a feasible unit network, with possible coincident vertices pruned. This establishes the mathematical equivalence for this model; the full extraction/realization proof is not yet kernel admitted. Regional search remains exponential in region size (O(3^k) split enumeration).
- At positive rank r, any terminal of rank at least r requires a path crossing there. If two terminals have meet rank < r, their crossings must differ. Pairwise separated witnesses therefore inject into network vertices; summing across disjoint ranks lower-bounds the unit edge count. Lean source proves meet-rank monotonicity, separation, witness injection, binary branch raising and hierarchy telescoping. Unit-step crossing and full hierarchy completeness remain the exact formal welds.

### Executed acceptance
194 records, 170 distinct demands; cached greedy 1206 edges, 28561 meet evaluations, 428415 coordinate minima, 479321 heap comparisons, 28561 pops including 28392 stale. Previous 818805 meet evaluations. Exact regional caps 8/10/12/14 produce 1205/1203/1203/1197 edges for 28811/129020/1141875/5079120 split transitions. Each replay checks all original rows. Independently checkable rank-cut lower bound 942; remaining gap 255. Exhaustive 255 nonempty 3-bit target sets and original 4-bit greedy counterexample passed exact hierarchy vs lattice oracle; greedy 6, optimum 5. Single-chain reroute and bottom-up greedy rank cover were evaluated separately without improvement; do not replace the incumbent with them. The committed source body was rerun in the authoring JS runtime, not the native Node wrapper. No CI or formal kernel run.

### Next exact payments
1. Use rank-cut gap localization and exact regional support to select mixed regions rather than growing every subset cap. Couple rank choices across successive layers; improve the bound by exact small cover/packing and validate every emitted witness. Charge discovery and verification independently. Retain 1197 as the current unit-edge incumbent.
2. Weld the original unit-step path crossing, full tree-to-binary extraction/meet normalization and finite subset recurrence completeness into the existing Lean/Agda owners. Source-written is not kernel-closed.
3. Use the existing Sudoku exact-cover boundary join, support reopening and original-record replay patterns for separator-directed refinement. Go/game sharing is allowed only with full legal-state/history identity; no game implementation reuse has been established in this cut.
4. Lower actual live queue, subset transitions, allocation, original record indexing and replay into Blaze source clock; consume Vesper original evaluator/codec, not a surrogate. Unknown inhabited SAT acquisition remains C1; no P vs NP promotion.
5. Maintain source attribution, explicit input and evidence provenance, failure/refusal reporting, testable acceptance and accessible documentation. No ISO/ITIL/NIST conformity claim without a scoped audit.

### Component flow (C4-style)
Original fixture → immutable demand index → cached meet frontier → regional exact solver → unit path replay.
Original fixture → rank-cut witness generator → independent witness verifier.
Replay and verifier → bounded acquisition result → Blaze/Vesper consumer (native weld open).
