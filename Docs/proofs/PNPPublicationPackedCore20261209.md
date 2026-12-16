# PNP §137 — Publication-local core reuse and sparse original-row updates

Status: sourceBacked (executed controls); candidate (native theorem source); leafOpen (Clay endpoints).
Parent: [P0 roadmap](../roadmaps/ClayP0PolynomialCoverageEndpoint20261124.md). Predecessor: [§136](PNPCutModularObstruction20261209.md). [External donor audit](../roadmaps/PNPExternalDonorIntegration20261207.md).

[Visual proof](../roadmaps/figures/PNPPublicationDelta20261209.svg) · [PlantUML](../roadmaps/figures/PNPPublicationDelta20261209.puml).

## Exact extension across publication

Let A_g be the active obstruction family at a clean parent P; at generation h let A_h be current. For v newly selected, a current core C contained in P∪{v} either contains v or was not in A_g. Otherwise C is an old active core contained in P, contradicting the parent certificate. Retirement alone cannot invalidate a negative result. The journal may overapproximate the active difference (e.g. a reinserted ID), never omit an active new core. Every journal entry is checked against its current publication stamp and active membership. Skip duplicate tests for cores containing v. First-hit order is the original increasing pivot followed by current insertion order. Old surviving hits precede later publications within the same pivot. Unknown/foreign token, malformed extension or expired journal uses the existing full lookup. Precharge publication changes before mutation. The bounded journal does not certify absence of arbitrary original-source obstructions; it certifies absence from this active proof-backed index only.

The [original index](../../scripts/check_pnp_mixed_source_certificate_20261129.js) now has optional publication-window, sparse support and pivot-group modes. Native [Agda owner](../../DASHI/Mathematics/Complexity/PNPHyperfabricConsumerExact.agda) and [Lean cross-reference](../support/reference/CutModularObstructionExact.lean) state the two-candidate covering result and retirement transport. Native kernel and actual ordinary-machine refinement are not paid.

## Proof construction and packed geometry

The [original cover receiver](../../scripts/check_pnp_rooted_hypergraph_trade_20261208.js) in min-core mode defers blocked-alternative collection until all searched branches return negative proofs dependent on the branch. A witness or ancestor-independent core already determines the result without that row-exhaustion proof. When needed, the original blocked alternatives, tie order, child proof DAG, original conflict checks and complete exhaustion replay remain unchanged.

For support inclusion, partition original coordinate indices into 32-bit words. A core is contained exactly when every nonzero core word is contained in the corresponding selected word. Decode the selection lazily once per query; store only nonzero core words; stop at first failed word. Charge decoding, sparse storage, dispatch and visited words. This changes representation, not the core's source semantics or proof identity.

For original uncovered row set R and available variable set A, selecting v removes covered rows incidence(v) and all available variables conflicting with v. An available variable cannot meet a covered row. Each uncovered row j therefore has degree |row(j)∩A| and after selection its new degree is that degree minus the number of removed variables incident to j. Covered rows receive sentinel -1. Move each touched row between its original degree postings using local uint32 blocks and counts; enumerate rows in increasing original index order. Forced single-child paths may own their arrays; branching nodes copy. Retain BigInt original selection and conflict masks. No unsupported local modular/trail combination is silently admitted.

Optional second index groups each added-coordinate posting by original required pivot. Absent pivots cannot hit; ascending surviving pivot and insertion order preserve the first-hit policy. On the tested cohort group bookkeeping outweighs reduced core checks, so do not promote.

## Final-source qualification

Source head f4ee6f71faebaad2c7b426d6a787971765f3d484 (executable code unchanged by subsequent documentation). [Complete receipt](../../scripts/receipts/pnp_publication_packed_20261209.json), [independent Python controls](../../scripts/check_pnp_publication_packed_20261209.py). Fixed seed 1342026, original six dense sources, each arm shares its own 80M logical cap and original witness replay. These are individual comparisons, not an uncharged portfolio. First witness is not a completed model count.

| k,t | §136 combined | journal + deferred | sparse + packed | status |
|---|---:|---:|---:|---|
| 40,0 | 11650827 | 11286108 | 9606313 | WITNESS |
| 40,1 | 2112100 | 2106291 | 2069235 | WITNESS |
| 48,0 | 33016314 | 31540976 | 23379377 | WITNESS |
| 48,1 | 31332393 | 29931191 | 22867499 | WITNESS |
| 64,0 | cap | cap | cap | UNKNOWN |
| 64,1 | 7250041 | 7174492 | 6723992 | WITNESS |

Publication alone originally reached 45031 nodes on k64t0; deferred reached 45286 before later conservative charging of journal candidate dispatch. Final source journal + deferred reaches 45228, sparse 56106, sparse + packed 66090, grouped 66055. Baseline §136 reaches 43649; §135 reaches 23537. All five completed cases preserve branch/node/core-hit/backjump counts. The grouped arm reduces k64t0 coordinate candidate tests from 2191305 to 534000 but does not improve full work. Sparse alone slightly regresses k40t1; the combined packed arm improves all five completed cases. All new policies opt-in.

Each of four campaigns has 64 exhaustive small source controls; additional publication test has 2048 parent attempts, 264 extension comparisons, 510 intervening insertion attempts, explicit expiry/empty/foreign controls; sparse test 1024 comparisons including 32-bit boundaries; grouped test 2048 comparisons. Existing index regression 244800 queries. Independent Python: 384 publication family cases, 12288 sparse containment comparisons, 194118 full row-degree recounts across 2988 residual states. Rendered and inspected independent publication diagram. No CI or kernel run. No proof-system-to-machine transport, default change, merge or terminal promotion.

## Actual remaining gaps

C1: k64t0 still inhabited and unresolved at cap. The original row-exhaustion search is cheaper, not uniformly affordable. Next inspect proof archive saturation at 2048 retained entries and exact bounded active-proof reuse, preserving proof dependency ownership and charging all work. Do not mistake a cap on published IDs for a cap on DAG memory.
C2: source-recognized fixed-code policy with native refinement and uniform common ordinary-machine clock.
H1: actual universal original-machine failure. External restricted proof-system and branching-program separations are useful negative controls and source families, not this theorem.
H2: native conditional composition; D=1440 max(1,p)^2 unchanged.
S1: universal successful-bound existence.

Quality gates: exact source identity, first-hit ordering, fail-closed publication, cap accounting, no default promotion without independent evidence. Standards guidance used as engineering controls, not audited certification.


Continuation: [§138 indexed proof receipt cells](PNPProofReceiptCell20261209.md). Active-root vs historical dependency separation is now implemented with bounded slot recycling, original proof replay, dependency closure reopening and refusal-atomicity controls. FIFO cap2048 is not promoted; the independent local packed adjacency improvement and narrow retention experiments retain UNKNOWN on the unresolved hard source.
