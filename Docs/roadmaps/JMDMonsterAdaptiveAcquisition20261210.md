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
