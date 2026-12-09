# §143 — One global affine kernel, complementary Boolean section tables and root receipts

Status: bounded source implementation and independently replayed finite controls; Agda source written, native kernels and ordinary-machine clock outstanding. No universal P/NP conclusion or default promotion.

## 1. Global complement, not sibling-relative chart

For a fixed admitted positive exact-cover incidence source A, original active columns V and integer target t=1, split V=I disjoint-union complement(I). Put U_I=im A_I. The field-compatible label chart is B_I=U_I intersect (t-U_complement). If A x0=t over F3, then

    B_I = A_I (x0 restricted to I) + A_I (ker A restricted to I)
    A_I (ker A restricted to I) = U_I intersect U_complement.

Forward: a global kernel relation has zero total contribution, so its two projections are additive inverses. Reverse: given u=A_I a=A_complement b, (a,-b) is an original global kernel witness. Compose the existing AffineBoundary offset/shift and source split/join; not a Boolean relaxation. For children J,K of I and outside O, s_J+s_K+s_O=t implies s_K+s_O=t-s_J and s_J+s_O=t-s_K. Thus genuine parent restrictions remain in both globally complementary child charts. The root chart has dimension zero and target t, whenever the field system is consistent.

The existing [PNPF3SyndromeBoundaryExact](../../DASHI/Mathematics/Complexity/PNPF3SyndromeBoundaryExact.agda) GlobalComplement proves child-complement identities; [PNPF3CollectiveNormalExact](../../DASHI/Mathematics/Complexity/PNPF3CollectiveNormalExact.agda) ProjectedKernelCut supplies both projection/intersection directions and AtTarget transport via the existing AffineBoundary. The original F3 field associativity orientation is retained. No rank reification or kernel-check claim.

## 2. Exact sparse projection and bounded decomposition receiver

In the same original exact-cover receiver, the optional coverF3Global arm retains packed elimination provenance in original column coordinates. Independent pivot columns and each dependent-column relation determine one particular solution and a triangular global kernel basis: each dependency has its own newest nonpivot coordinate, hence the relations are independent, and elimination shows rank+nullity equals original active column count. Explicitly sum each returned relation against original incidence to check zero, and sum the particular solution to check t.

A source tree consists of original active column IDs, exactly one leaf per original column, binary internal nodes. Reject duplicate, missing, foreign or malformed leaves. Supplied donor trees use coverF3GlobalTree; source-derived balanced row-order and original-order trees are only bounded candidate heuristics. They are NOT the external FPT discovery algorithm.

At each leaf, distribute its contribution to the particular solution and each dependency. At each join add the two projected contributions of the same dependency; a zero contribution disappears. Retain sparse maps by relation ID and merge smaller into larger, then row-reduce the nonzero projected vectors to the cut direction basis. This is the exact projection of the entire global kernel, not an independent relaxation of each child. Check root has no surviving kernel contribution and affine origin equals t. Repeated inside/outside rank charts remain an optional comparator (coverF3GlobalRankChart). Width/work refusal returns to the original receiver without SAT or UNSAT authority.

## 3. Boolean information-set improvement

For an affine subspace of F3^m of dimension d, an information set of d pivot row coordinates projects bijectively onto F3^d. In descending pivot order, the coefficient of the current basis vector is uniquely determined by the desired pivot trit; lower pivot vectors cannot change the already fixed higher pivots. On the actual Boolean contribution restriction only 0 and 1 are possible at each pivot. Thus at most 2^d candidate labels need be examined, not 3^d. Check every remaining original row for Boolean validity. This also proves |B_I intersect {0,1}^m|<=2^d without any claim that these field labels have Boolean lifts. Ternary enumeration is retained as an audit/comparator.

Let T_I[s] count original Boolean selections in I having integer row sum s, with s in the global chart and Boolean. At a singleton original column v, the two possible selections contribute 0 or the original nonzero incidence column, retaining original identity. At a binary join of disjoint original column sets, only s_J and s_K with disjoint row support may compose. The integer sum is then s_J union s_K. Every valid parent selection restricts uniquely to the two original child selections, and every such compatible pair reopens the parent selection. Thus T_I[u] is the sum over s_J+s_K=u of the products T_J[s_J] T_K[s_K], with explicit integer-disjointness and global-label guard. Counts are BigInt, one original representative is retained and replayed; first-witness mode preserves existence, not multiplicity.

The join probes min(|T_J||T_K|, |B_I^Boolean| min(|T_J|,|T_K|)) candidates using the fact that u and s_J uniquely determine s_K; no pair multiplicity is lost. If every cut dimension <=d, <=2^d labels per node and <=4^d candidate probes per join. On a supplied n-column binary decomposition there are 2n-1 nodes; this is a conditional table bound, excluding discovery, chart computation, arithmetic, bit-length and witness storage. The current dense negative replay has its own charged cost. Width cutoff is a policy, not a statement of universal small width.

## 4. Original root obstruction receipts

A complete empty producer table alone has no proof authority. Optional coverF3GlobalNegative emits a root-only global-cover receipt (tree of original column IDs), independently reopened against actual active original incidence by a separate dense F3 reducer. It checks tree coverage/disjointness, computes each whole-complement span directly, and folds Boolean reachable supports with integer-disjointness. It neither trusts the producer kernel/chart, count, chosen witness nor cached labels. Every true original solution must survive this independently checked table recursion; missing target at root implies original impossibility. A refused replay is never an empty proof.

The empty selected core is valid only for the original root carrier after the existing source admission/fixed-unit normalization. Snapshot pack/reopen retains source scope and tree; duplicate/missing/foreign labels are rejected, and independent checker replay is charged. No arbitrary conditioned prefix rebinding is asserted. The existing [PNPHyperfabricConsumerExact](../../DASHI/Mathematics/Complexity/PNPHyperfabricConsumerExact.agda) RootFoldAuthority transports complete target-table absence into SelectedCore.Dead on the empty selected mask; actual finite-table completeness and native checker acceptance remain separate. Public receiver status vocabulary stays UNKNOWN / cover obstruction exhausted for checked zero; not a new unchecked UNSAT ABI.

## 5. Qualification

Final JS source campaign: 334 controls (128 exhaustive small, 180 additional seeded small, 20 structured, four supplied-tree validation, two explicit refusal); 308 first-witness/early-cut, ternary and rank comparator checks; 2,683 chart information-set audits; 83 empty sources with 83 independently verified root proofs and 249 independent replays, snapshot reopening and tamper rejection. Prior 154 recursive controls reproduced. Local independent Python oracle (no producer imports): 120 random binary incidence sources, 2,872 direct intersection/projected-kernel and information-set comparisons, 2,304 affine inhabited cuts, 120 original integer count comparisons, 49 empty. Executable campaign was run in connector V8 against fetched JavaScript; Python oracle run locally and exact committed blob verified.

Matched anchored §142-style original source wrapper at width2:

| Control | Original count | Global Boolean fold work | Ternary/pair comparator work |
|---|---:|---:|---:|
| bridge k8 | 256 | 10,775 | 11,135 |
| bridge k16 | 65,536 | 31,088 | 32,270 |
| bridge k32 | 4,294,967,296 | 99,606 | 103,582 |
| nested k16 rotated | 65,536 | 100,442 | 103,758 |
| nested k32 | 4,294,967,296 | 359,278 | 372,055 |

§142 reports 87,966 for the anchored bridge k32: the new matched end-to-end total is higher, not a blanket improvement. Rotated nested k16 improves from the §142 reported 165,832 parent-chart policy to 100,442, though not every gauge/policy has identical expenditure. Separately, direct unanchored bridge k32 repeated-complement rank method 409,932 versus shared-kernel Boolean fold 42,384; this is an apples-to-apples direct receiver comparison, NOT a comparison to the anchored §142 total. Direct nested k32 completes in133,534; repeated-rank comparator exhausted its 8M direct campaign allowance. Logical work is not elapsed time, native memory, or ordinary-machine time.

Hard original planted k64t0, matched 80M logical allowance: baseline 107,797 nodes UNKNOWN, global prepass 106,451 nodes UNKNOWN; 999,990 prepass work, rank184 nullity176, no completed cut. Optional early-cut proof tests the two source candidate root cuts using projected independent global kernel relations; both reach rank >=4 after eight relations under width cap3, spending160,127 and leaving107,587 ordinary nodes UNKNOWN. This is refusal of those two candidate trees only, NOT minimum branch-width. No default promotion; prior baseline remains strongest on this dense window. Node counts do not measure distance to an actual solution.

## 6. External donor and remaining terminal obligations

Choi–Korhonen–Oum, Branch-width of represented matroids in matrix multiplication time, [arXiv:2605.14428v2](https://arxiv.org/abs/2605.14428v2), revised 13 July 2026; prior Hliněný–Oum 2008 and Jeong–Kim–Oum 2021. For represented matroids over fixed finite field, bounded-width discovery/refusal in O_(k,F)(n^2)+O(n^omega) for square representation, with standard-form overhead for rectangular representation. Their algorithm itself is not yet integrated/executed; the checked donor-tree ingress and global table consumer are implemented. The connectivity dimension rank(A_I)+rank(A_complement)-rank(A) is the correct parameter (up to width convention). Large width of individual candidates and FPT cost in fixed k do not settle the unrestricted problem.

C1: actual affordable source-wide decomposition discovery or alternate source-recognized contraction on general connected sources. C2: native fixed-code, portable proof-table/row-checker realization and common ordinary-machine clock. H1: universal calibrated original-machine failure, not a cut-width refusal. H2: native universal conditional composition, D=1440 max(1,p)^2 unchanged. S1: universal successful-bound existence. All terminal endpoints remain OPEN. No subagents, CI, merge, Agda/Lean acceptance, standards-certification or universal success/lower-bound claim.
