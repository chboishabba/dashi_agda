# PNP §139 — Compose checked cells and observe only at publication

Parent: [P0 roadmap](../roadmaps/ClayP0PolynomialCoverageEndpoint20261124.md). Predecessor: [§138](PNPProofReceiptCell20261209.md).

Status: sourceBacked (executed controls); candidate (native source); leafOpen (Clay endpoints).
[Receiver](../../scripts/check_pnp_rooted_hypergraph_trade_20261208.js), [Agda](../../DASHI/Mathematics/Complexity/PNPHyperfabricConsumerExact.agda), [receipt](../../scripts/receipts/pnp_cell_composition_20261209.json), [visual](../roadmaps/figures/PNPComposedProofCell20261209.svg). Qualified source head 58321cbbe3aaa87d621163d05c24ebc1dc302c86.

## Original source-bound composition
Reuse SelectedCore.rowExhaust, transportDead and §138 ProofReceiptCell. For each actual original row alternative t a retained child receipt certifies a support K_t contained in C union {t}. A valid original assignment containing C must select a row alternative t; the child receipt contradicts validity. Blocked alternatives use original conflict witnesses. The executable union of child supports minus the discharged branch coordinate and original blockers supplies C. This is an instance of indexed receipt composition, not an identification of arithmetic and SAT objects.

Each private constructed proof object receives its checked conclusion immediately after the existing complete local row exhaustion check, including checking each child object's retained conclusion against its support. Publication uses this conclusion rather than recursively traversing the same interior. Historical edges reference private proof objects, never recycled slots. Fresh snapshot reopening reconstructs new objects and independently verifies original source rows and dependencies. Foreign scope, altered conclusion and forward edge refused. No external token, cross-run persistence, native memory bound or proof irrelevance asserted.

Width is only a publication predicate. Forced rows never publish; their width need not be observed. Enumerate at most cap+1 bits for branching supports. The whole proof and mask survive refusal. The optimized arm omits exact maximum historical proof width; its observed maximum is truncated. Logical budget only, not an ordinary-machine clock.

## Executed result
Original six sources, 80M cap per arm, active cap64 and width3, packed adjacency, replay and recycle. Matched order:
| k,t | baseline | composed | width gate |
|---|---:|---:|---:|
| 40,0 | 8366513 | 8013629 | 7045077 |
| 40,1 | 2069177 | 2069453 | 2036940 |
| 48,0 | 19881221 | 18385697 | 15740582 |
| 48,1 | 19803780 | 18192520 | 15585175 |
| 64,0 | UNKNOWN | UNKNOWN | UNKNOWN |
| 64,1 | 6394348 | 6395734 | 6017178 |

Five completed original-source witnesses, matched node/branch/hit/backjump traces and width-arm publication attempts. Hard source: 79926 -> 86268 -> 107797 nodes, cap fully spent; 18798 width checks, 74078 skipped forced-cell width observations, 17514 over-width refusals. Independent fresh snapshots on two dense composition controls: 64 roots/4464 nodes/4455 edges and 8 roots/8 nodes/0 edges, three tamper refusals each.

64 exact count/snapshot controls per cell and width arm. Three projected-degree orders each 64 controls; hard case 81084/80930/84227 nodes, all UNKNOWN, no promotion.

## Detached incidence sections
At a residual cut, disjoint components R1,A1 and R2,A2 have no available variable crossing. Verify original row alternatives and variable incidence, retain the same chosen prefix, reconstruct local postings, solve components under original proof authority. Union disjoint local witnesses; exact counts multiply (first-witness mode is not full count). An original negative component receipt applies globally at that prefix. Reuse Incidence and TypedHyperfabricCore to glue assignments under no-crossing.

16 explicit controls all split and match original exhaustive counts/status. Scan up to 12 rows at every fourth recursion depth on dense sources: zero splits; five witnesses retained at slightly higher work; hard case 85787 nodes. No promotion. Connected boundary-conditioned separator discovery remains the actual weld.

Independent local Python: 2816 width comparisons, 421 finite row-exhaustion compositions, 480 disjoint model-set products. Final fetched JS executed all four modes plus 244800-query index regression. Agda/Lean kernels unrun, no CI/default changes. Visual rendered and inspected locally. No universal result.

## Next
C1: discover a connected original-source separator; retain conditional child section/witness and negative receipt, compare all-in cost. Hard inhabited source UNKNOWN.
C2: portable original-source proof, actual fixed-code native refinement and common ordinary-machine clock.
H1: universal calibrated original-machine failure, not restricted Tseitin/branching-program bounds.
H2: native conditional composition, D=1440 max(1,p)^2 unchanged.
S1: universal successful-bound existence.

Continuation: [§140 original F3 boundary and retained local fibre](PNPF3SharedBoundaryFibre20261209.md).
