# PNP §138 — Indexed proof receipt cells, bounded active roots and exact reopening

Status: sourceBacked (executed finite controls); candidate (native theorem source); leafOpen (Clay endpoints).

Parent: [P0 roadmap](../roadmaps/ClayP0PolynomialCoverageEndpoint20261124.md). Predecessor: [§137 publication-local core reuse](PNPPublicationPackedCore20261209.md). [Visual proof](../roadmaps/figures/PNPProofReceiptCell20261209.svg).

## Reuse the canonical 369/Hyperfabric spine

The user's arithmetic-receipt observation (9 December) applies to the original selected-core proof: a mask is a query projection, not a complete proof cell. Reuse [QueryFactorisationSufficiency](../../DASHI/Core/QueryFactorisationSufficiency.agda), [ConsumerFibreRepairExact](../../DASHI/Core/ConsumerFibreRepairExact.agda), [FactorisationSpineCrosswalkExact](../../DASHI/Core/FactorisationSpineCrosswalkExact.agda), [CoarseFineRelativeFibreExact](../../DASHI/Core/CoarseFineRelativeFibreExact.agda) and [existing PNP source owner](../../DASHI/Mathematics/Complexity/PNPHyperfabricConsumerExact.agda). The latter already owns actual source incidence, SelectedCore.Dead, rowExhaust, SuffixConsumer and CoreGeneration. Do not duplicate these definitions. For source/version s, the fine receipt is the dependent cell Σ s Σ C Dead_s(C), where Dead_s(C) is an original-source proof of no valid assignment containing C. A mask is sufficient for a containment query only in the declared active source/index. It does not recover the source or proof. A concrete same-mask/different-source collision is written in ReceiptCollisionControl; both Boolean sources are inhabited, the common contradictory selected support is dead in both. Source-aware factorisation and necessary fibre repair use the canonical constructors. Dependent indexing prevents arbitrary mismatched source/proof gluing; no proof irrelevance or generic arbitrary-state reconstruction claim.

Relevant existing sibling work inspected at [#1559 84b387eb](https://github.com/chboishabba/dashi_agda/tree/84b387eb8d9bcd33e6a7eef992edc42cb32a80ee): ModularHyperfabricSharedReplayExact (blob 7f4bb82724864fe84dc80d10e9258614002ce4c4, persistent append and exact checkpoint weld), ModularHyperfabricCertifiedConsumerCutExact (8d00ac16b2e0e1c6dc99cba3a7ff62113c8386cf, certified stopped fork and independent reads of older dependencies), ModularHyperfabricOperationReceiptExact (917b1a68e50056fe65c114e21c9b80f2787fdcf5, context-bound operation graph and label payload). These are source crosswalks; no dependency or branch merge. Classical dependency reachability, topological DAG serialization, reference sharing and bounded caches are prior art. The DASHI specialization is the exact original source/selected-core and publication-index weld.

## Publication identity and bounded active observer

The physical slot is not the immutable Id of §137 CoreGeneration. Use (slot, publication) as logical identity. Example: parent P={a}, old slot mask {a,b}, newly selected c, republished same slot with mask {a}. Old slot was clean; the new mask hits without containing c. Therefore reuse of a slot without the publication coordinate is unsound for a negative certificate. Check currently active generation stamp; compare exact first hit in current original pivot/insertion order; fall back on incomplete history. Retirement alone never introduces a hit.

The [original index](../../scripts/check_pnp_mixed_source_certificate_20261129.js) accepts an optional active frontier cap, precharges complete retirement and publication, handles subsumption first and evicts the oldest surviving active entry only if needed. The [original cover receiver](../../scripts/check_pnp_rooted_hypergraph_trade_20261208.js) stages one candidate slot, releases retired and subsumed slots and reuses them. At most cap+1 physical slots, cap active roots. Recycled mode requires source replay. Historical child edges keep proof-object references, never mutable slot IDs. A refused insertion does not publish; the caller clears the staged slot. The proof DAG, recursion stack, journal and original input are separate resource dimensions. No bound on total retained proof objects or physical garbage collection follows from the active cap.

## Gluing and compact reopening

For roots R and dependency edge relation E, live(R) is the least dependency-closed set containing R. Equivalently a cell is live iff it is reachable from some root. Hence live(R∪S)=live(R)∪live(S); cardinality is additive minus the cardinality of their shared closure. This is the recoverable duplicated replay seam, not a claim that subtracting arbitrary constraints preserves original SAT. The actual rowExhaust operation discharges each branch choice only after every original row alternative has a verified obstruction (or blocker); repeated dependencies can be shared, not omitted.

Optional snapshotProofs packs the dependency closure of the active roots and, on exhaustion, the final root, once per object with children before parents. The frame carries local source scope {n,H,C,fixed}, remapped child indices, original row or modular combination data, and claimed root masks. ReopenSnapshot creates fresh proof objects and verifies every cell against the original residual rows through verifyCore; all child IDs must precede the node; root masks must equal derived masks. The scope check is in-process object identity, not a durable cross-execution original-F serialization or portable receipt authentication. Original normalized ingress and final witness checks remain in the existing receiver. The explicit frame is an optional replay audit; it is not used to speed search, and no physical memory reclamation is measured.

The two dense 120-element replay controls at active cap32 have 32 roots/32 cells/0 dependency edges (first) and 32 roots/301 cells/301 dependency edges (second). They independently reopen and reject a wrong root label, foreign source scope and forward edge. 64 small original count controls, all snapshot paths, 14 exhaustion roots and 118 tamper refusals. Both dense witnesses survive the charged snapshot and tamper tests.

## Packed original incidence and actual work

Retain both original BigInt available mask A and local uint32 availability words. For selecting v, the actual removed set is A∩conf(v). Walk original precomputed conflict neighbours, check local availability, clear the selected local bit, and decrement precisely the uncovered incident rows. The original masks remain authoritative, and small-control audits compare the local words to the actual original mask. Row tie scoring visits original row incidence and sums identical values over the surviving choices. Covered rows remain sentinel -1. Copy the packed words only at branching parents; forced children own the working arrays. No changed row ordering, new solver, planted input or uncharged portfolio.

Final-source replay from 3c5857a6caebaa14612948c381306dd814aeddc4 (implementation blobs recorded in [receipt](../../scripts/receipts/pnp_receipt_cell_frontier_20261209.json)). Original 80M per-arm logical allowance and seed 1342026; dense same-trace comparator does not enable the separate full DAG replay option.

| k,t | §137 packed | §138 packed adjacency | result |
|---|---:|---:|---|
| 40,0 | 9606313 | 8792566 | WITNESS |
| 40,1 | 2069235 | 2088006 | WITNESS |
| 48,0 | 23379377 | 20841306 | WITNESS |
| 48,1 | 22867499 | 20336451 | WITNESS |
| 64,0 | cap,66090 nodes | cap,77683 nodes | UNKNOWN |
| 64,1 | 6723992 | 6489178 | WITNESS |

Completed five retain all node/branch/core-hit/backjump counts. Small k40t1 regression retained. With full original proof replay enabled on both arms, the old §137 policy reaches 63607 hard-case nodes, 2048 attempted publications and 2575 eligible skipped; FIFO cap2048 reaches 59097, 4036 attempts, 1718 evictions, zero skips, no witness. This confirms the previous attempted-record cap was saturated, but publication itself costs work. Do not promote unrestricted FIFO.

With packed adjacency and full replay, historical cap baseline 74771 nodes, 2048 attempts and 3459 skipped. Active-cap/width sweep on the SAME hard case, not a blind validation cohort: 64/3→79926 nodes; 256/3→79129; 1024/3→78864; 256/4→75220; 512/5→73867; 2048/8→67929. Every case UNKNOWN. Best observed 64/3 is selected from this sweep, not a uniform policy. Separate explicitly doubled 160M diagnostic with 64/3 reaches 163513 nodes, still UNKNOWN. Do not infer that the witness is near or that finite cap expansion proves uniform success. Search trace can change under retention policy; no claim of same trace for FIFO/narrow-width arms.

## Verification

Actual fetched-source V8 execution: 64 exhaustive original small controls per adjacency/recycle/snapshot mode (same source family, not unique counts across modes), 2048 recycled index comparisons, 2046 slot reuses, 1062 FIFO evictions, all 240 precharge boundary attempts (70 refused with unchanged frontier and stats; 170 committed), 1680 post-attempt exact token/full-query comparisons. Prior supportCoreIndexCampaign 244800 queries; prior packed mode 64 small and all six dense reproduced. [Independent Python](../../scripts/check_pnp_receipt_cell_20261209.py) locally executed: 33866 complete finite DAG/root closure checks, 102846 retained edges, 23845 shared closures; 22750 family extension checks, 35400 hits, 12600 same-slot changed-publication hits without new coordinate. Visual SVG rendered and inspected. Native Agda source includes concrete collision and logical publication identity; no native kernel run, CI, default change, merge or terminal promotion. Logical charged work is not an actual ordinary-machine clock.

## External source reconciliation

[Donor audit](../roadmaps/PNPExternalDonorIntegration20261207.md) now distinguishes already-owned definitional Tseitin circuit transport from the donor's graph-Tseitin characteristic separation. Pincer exact named theorem not located in scoped searches, not asserted absent from every branch or vendored dependency. No new donor solver or duplicate owner.

## Terminal ledger

C1: acquisition cheaper; remaining k64t0 original witness and universal affordable acquisition open. The next geometry should use the existing suffix-language and cofactor owners to seek a source-bound separator/compatibility certificate shared across sibling branches. A zero-language certificate must bind the original residual and complete external boundary; no mere hash, count, or missing active root can certify absence. Do not replace actual discovery with more cache tuning alone.
C2: actual fixed-code native source replay, portable original-source frame/codec, dependency cost and uniform ordinary-machine clock remain.
H1: universal calibrated original-machine failure remains; donor restricted proof-system/program bounds do not transfer by naming.
H2: native conditional composition, D=1440 max(1,p)^2 unchanged.
S1: universal successful-bound existence remains open.
No Clay resolution, no audited standards certification.

Continuation: [§139 checked-cell composition and bounded publication observation](PNPComposedProofCell20261209.md).
