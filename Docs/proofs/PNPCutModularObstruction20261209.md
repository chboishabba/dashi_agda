# PNP §136 — Signed cut obstructions and exact negative-query reuse

Status: sourceBacked (executable controls); candidate (native proof source, not kernel checked); leafOpen (Clay endpoints).

Parent: [P0 roadmap](../roadmaps/ClayP0PolynomialCoverageEndpoint20261124.md). Predecessor: [§135 dead-language obstruction](PNPDeadLanguageObstruction20261209.md).

[Visual proof](../roadmaps/figures/PNPCutModularObstruction20261209.svg) · [PlantUML flow](../roadmaps/figures/PNPCutModularObstruction20261209.puml)

## Original consumer and 369 geometry

The original signed exact-one rows, not an affine relaxation, decide acceptance. Write the original integer equations as Ax=b (a negative Boolean occurrence contributes 1-x). At a cut P|U, a field row combination λ with λᵀA_U=0 and λᵀ(b-A_Px_P) nonzero certifies rejection. Its support is the retained signed coordinates, including negative assignments. Retained future units need only hold on accepting continuations. Reopening or accepting a branch still requires the original consumer.

Reverse-order pivot elimination produces projected row equations for every fixed-order cut; a prefix is field-extendible exactly when it satisfies the constant equations and pivots wholly in that prefix. Pivots outside the prefix can be solved in increasing coordinate order. This characterizes field extensions only. Boolean extensions can be absent despite field consistency.

Use the existing [Base369 field](../../DASHI/Foundations/Base369TriTruthField.agda) and [finite-linear API](../../DASHI/Foundations/FiniteLinear/F3Subspace.agda), not a new interpretation of ternary values. The field is F3, not integers modulo 3^r. Four rows with selector a and three of four x coordinates sum to 4a+3Σx=4. Modulo three only a=1 remains. This is a genuine width-one negative-selector certificate. Modulo two the corresponding example needs another fixed coordinate. The original Boolean solution is uniquely (1,0,0,0,0).

## Actual source weld and negative results

The [existing executable consumer](../../scripts/check_pnp_rooted_hypergraph_trade_20261208.js) checks source row combinations independently before a prune. The static modular receiver is opt-in: 68 small controls passed, but all six dense heldouts produced zero prunes. Both previously completed static quotient cases lost completion under the unchanged 80M cap. Do not promote.

At an actual cover cut, the local receiver checks at most 32 narrow residual rows (F2 degree two; F3 degree two or three), reconstitutes the original row combination, obtains original conflict blockers for unavailable coordinates, and invokes the same selected-core learn/backjump path. 66 small controls passed. On the closed F3 control nodes fell from four to one and work from 1720 to 1464; on the F2 odd cycle nodes fell from three to one and work from 753 to 623. Dense F2 prunes were 6,0,2,5,2,0; F3 added none. There is no net dense work gain. The reversible ledger and least-value ordering likewise failed to justify promotion. These are bounded negative results for these policies, not general lower bounds.

## Exact work reduction

For active family A_g at generation g, if no C in A_g is contained in P, and C is contained in P∪{v}, then v belongs to C. Check the incidence posting of v rather than the complete index. A stale or missing token triggers the original full lookup. Generation increments on active publication; retirement is included in publication; subsumed insertions do not change the active family. The token is bound to the private index; preserve original first-hit order. The same-set extension and posting identity is not a probabilistic cache assertion.

The existing [support-core index](../../scripts/check_pnp_mixed_source_certificate_20261129.js) is reused. The row score is factored without changing decisions: t(v) is the sum of current incident row degrees; for row j the score is the sum of t(v) over available v in j minus degree(j)^2. This follows by excluding j from every term. A forced single-child chain may transfer ownership of its working degree arrays because there is no competing sibling; branching parents retain copies.

All options remain opt-in. Under identical 80M logical caps and original decision order:

| k,t | baseline min-core work | combined work | result |
|---|---:|---:|---|
| 40,0 | 17437653 | 11650827 | witness |
| 40,1 | 2242382 | 2112100 | witness |
| 48,0 | 58526070 | 33016314 | witness |
| 48,1 | 53930204 | 31332393 | witness |
| 64,0 | cap | cap | UNKNOWN |
| 64,1 | 8929900 | 7250041 | witness |

The five completed cases retain node, branch, core-hit and backjump counts. The inhabited 384-triple case k64t0 reaches 43649 nodes rather than 23537, but no witness within cap. Its combined run has 838 core hits, 5874 backjumps, 41346 delta queries and 2303 full fallbacks. This is a charged logical-work result, not native time or polynomial complexity.

## Formal and verification boundary

Native additions live in the existing [Hyperfabric consumer owner](../../DASHI/Mathematics/Complexity/PNPHyperfabricConsumerExact.agda): signed specialization, negative literal blocker, conditional retained-unit transport, generation extension lemma, actual Base369 row add/scale consequences and concrete selector proof. [Lean reference](../support/reference/CutModularObstructionExact.lean) models the same finite-field rejection and posting lemma. Neither kernel has been run. In particular, a complete native implementation refinement of the JS row extraction, bit-level pivots, replay and ordinary-machine cost is still unpaid.

[Combined final-source receipt](../../scripts/receipts/pnp_cut_modular_delta_20261209.json) · [Static/local/trail/scalar and prior-index regression](../../scripts/receipts/pnp_cut_modular_regression_20261209.json). 64 combined exact-count controls; 512 parent probes and 122 extension queries, including 37 intervening insertion attempts; explicit empty-core invalidation. Prior index campaign: 244800 queries. Independent Python/SymPy: unique original Boolean witness, 5120 set-extension cases, 7296 finite-field prefix comparisons against exhaustive field suffixes. Visual generated and inspected. No CI, native kernel acceptance, wall-clock qualification or default switch.

## Remaining P0

C1: complete inhabited k64t0 within a shared honest budget; then scalable semantic acquisition rather than merely bounded first witnesses. Next investigate publication-local invalidation and incremental proof/core construction, with exact trace and metering controls; neither is assumed paid.
C2: native source refinement, original-machine uniform clock and accountable semantic policy.
H1: universal calibrated failure remains open.
H2: conditional composition remains open; D=1440 max(1,p)^2 unchanged.
S1: universal successful-bound existence remains open.

Quality gates: preserve original source identity and provenance; reject unverified certificates and stale tokens; retain UNKNOWN on cap; compare full charged work, not only selected metrics; keep human-readable trace and diagrams. These are engineering controls, not ISO/NIST certification or a Clay solution.


Continuation: [§137 publication-local reuse and packed original-degree geometry](PNPPublicationPackedCore20261209.md). The generation-wide invalidation is now refined by a bounded exact journal, with original full-query fallback and unchanged first-hit policy.
