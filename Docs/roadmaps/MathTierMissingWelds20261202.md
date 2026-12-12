# Math tier missing welds — 2026-12-02

Scope: screenshot's 25 subjects; use existing DASHI owners before duplication.
Base inspected: 70b0f54974aafd7b8b6764e3391cccbf251d0fbe.
New proofs are source-written; no Agda kernel available in the authoring runtime.
No GitHub CI execution requested. Local independent checks exercised equivalent
formulae; exact committed regression script and Agda elaboration remain gates.
No claim of solving an open conjecture or breaking any cryptosystem.

| Subject | Existing owner / new cut | Remaining acceptance |
|---|---|---|
| Factoring | Crypto/ShorFactoring; RSA boundary and bridge | existing programme; no new attack |
| ECC | EllipticCurveFrobeniusExact, EllipticTwoDescentRoadExact | existing arithmetic; security distinct |
| P vs NP | CookLevinCircuitGCTBoundary, PR 1548 | costed universal lower bound |
| SHA-256 | MathTierPrimitiveContractsExact, public KAT | standard-conformance implementation, not inversion |
| AES | TopTenCryptoBlueTeamProfilesExact, dependency graph | existing correctness/security separation |
| Lattices | ML-KEM contracts | existing programme |
| Code-based | KEMCorrectness interface | scheme-specific correctness and validation |
| SHA-3 | public SHA3-256 KAT, typed hash model | standard conformance |
| ChaCha20 | TopTenCryptoBlueTeamProfilesExact | existing owner |
| Pairings | BilinearMap contract | instantiate actual group laws, nondegeneracy, protocol proof |
| Isogenies | Vub28IsogenyReceipt and normalization; GroupMap | actual curve morphism, finite kernel, surjectivity |
| HAWK | SignatureCorrectness contract | actual scheme conformance and verification |
| ETH | FiniteUniqueGamesSATExact | asymptotic uniform resource model and lower bound; bounded search is not ETH |
| Matrix multiplication | MatrixRankPermanentLPExact | rank-seven rational identities; recursive cost recurrence, general tensor rank |
| Smale ninth | MatrixRankPermanentLPExact | finite 2x2 primal-dual slack identity; general finite weak duality, strongly polynomial algorithm |
| Unique Games | OpenAIMathSourceAtlasExact family 102; FiniteUniqueGamesSATExact | arbitrary permutation chart transport, binary graph score; general weighted graph and gap theorem |
| RH | PR 1533 and RH/GRH | original analytic endpoint |
| NS | PR 1551, 1541, 1543 | existing Clay source obligations |
| YM | PR 1536, 1444 | actual continuum/OS source obligations |
| Hodge | finite Hodge, PR 1541/1551 | general cycle realization |
| BSD | elliptic descent, PR 1551 | general arithmetic/analytic equality |
| VP/VNP | CookLevinCircuitGCTBoundary; SignedMultiplicityObstructionExact; PR 1549 | general matching sums and asymptotic circuit lower bound |
| Collatz | Syracuse exact scripts | universal termination |
| Goldbach | GoldbachFormalObjects, GoldbachMachineReductionSOTAExact | all even integers |
| Twin primes | TwinPrimeSixWheelExact | global infinitude, not local sieve |

## P0
1. Kernel-check both complexity modules and crypto contract module locally.
2. Run scripts/check_math_tier_missing_welds.py locally. Equivalent independent
   execution observed 7 symbolic identities, 32 gauge assignments, 4 swap
   assignments, 278 truth tables; hash empty/abc digests observed. Committed
   script adds explicit hash known-answer assertions.
3. Extend matrix rank-seven recursive multiplication and finite signed matching
   sums using the existing signed multiplicity carrier (no duplicate GCT owner).
4. Generalize LP slack decomposition to finite indexed sums with exact
   nonnegativity proofs. Strong polynomiality requires a bit-cost-independent
   bound on arithmetic steps and polynomial intermediate bit lengths.
5. Weld permutation labels and binary signed scores to the existing MaxCut
   owners in PR 1548 / 1291; keep gap hardness separate from score preservation.
6. Extend existing SAT cost model to variable-count exponential scaling and
   quantifier-correct ETH statement. Search completeness is not a lower bound.
7. Crypto: public conformance and defensive contracts only. No security
   promotion from known-answer correctness. Existing dependencies remain owned
   by the crypto programme.

## Provenance
Strassen (1969), Gaussian elimination is not optimal; Valiant (1979),
The complexity of computing the permanent; Khot (2002), On the power of
unique 2-prover 1-round games; Impagliazzo and Paturi (2001), On the complexity
of k-SAT; Smale (1998), Mathematical problems for the next century.
NIST FIPS 180-4 and FIPS 202 for SHA families. Existing DASHI sources retain
their original attribution; this cut adds finite welds rather than claiming
ownership of these classical constructions.

Note: searches covered indexed default branch and PR title/body results, not
every file on every divergent open branch. Absence from search is not proof
of absence. Reaudit before extending overlapping modules.


## 2026-12-02 — second source-body audit (supersedes broad P0 items)

Inspected master source bodies and direct PR head files (#1548, #1549,
#1559, #1291), plus changed-file inventories for #1560, #1541, #1551.
The latter are inventories, not a proof of absence or kernel acceptance.
No divergent branch merge or CI.

### Recovered actual constructors; do not rebuild

| Existing owner | Exact reusable construction | Narrow remaining weld |
|---|---|---|
| master: BalabanClayGate4FiniteCoordinateMatrixCompositionExact | rectangularProductAction, matrixProductActsAsComposition, identityMatrixActsIdentically, coordinateOperatorCompositionExact | block rank-seven schedule over actual coordinate carrier; recurrence and cost including additions and memory |
| master: BalabanClayGate4PrimaryQkAdjointColumnExact | transpose/adjoint entry transport and finite column sums | LP signed slack fold over actual finite matrix entries; order and nonnegative products |
| master: Karp21FiniteWeightedMaxCutVerifierExact | Fin-indexed signed edges, edgeContribution, edgeListCutValue, threshold verifier iff | unique constraint label/phase transport to same edge list and score offset for equality constraints |
| master: Karp21SignedLaplacianCutExact | fourCutEqualsSpinQuadratic, edgeCutEqualsSpinQuadratic, signedLaplacianQuadratic | no new quadratic graph compiler; general label permutation constraints do not reduce to binary MaxCut automatically |
| master: Karp21SignedGraphScaleAndAppendExact | edgeListCutAppend, scaleEdgeListFourCut, scaledSignedGraphCutEqualsSpinQuadratic | actual weighted unique-game score bridge; hardness gap independent |
| master: PNotEqualsNPCookIndexedFormulaBridgeExact | canonicalVariablesBelow, cookToIndexed, indexedAfterCook, finiteAssignmentFromCook | no new support-bound construction |
| master: Karp21CookFiniteOccurrenceWitnessExact | formulaVariables, projectObservations, recoverAssignment, reconstructedEvaluationEqualsOriginal, cookCompactSatisfiabilityIff, compactCookWitnessAtMostCanonicalFormulaWord | source-written sparseSATSound/Complete now use actual owner; distinct variable count (not max Nat ID or occurrence count) remains required for ETH |
| master: CodedStandardHaltingPolynomialDeciderExact and CodedStandardHaltingPolynomialCostModelExact | actualSteps, execution, finishQuiescent, actualStepsOperationallyUnique, haltingStandardPolynomialCostModel | use actual halting clock without polynomial restriction to state subexponential hypothesis; identify original k-CNF and uniform exponent / variable-count metric |
| #1548 PNPDAGJointCostCutExact | CircuitAtCost, JointCut, toJoint/fromJoint, noJointGivesNoCircuit/noCircuitGivesNoJoint | no new circuit cut framework; universal exclusion of relevant budgets remains independent |
| #1548 PNPHyperfabricConsumerExact | preservesToClosure, closureToPreserves, obstruction, indexedClosure | instantiate actual consumer; no new history/time carrier |
| #1559 ModularHyperfabricCertifiedConsumerCutExact | signed Mass/Bounds, massOpSound, netLower/netUpper, consumer-relative Cut | matching polynomial signed channels on actual graph with valid cuts; no claim of cheap universal cuts |
| master: SignedMultiplicityObstructionExact | delta, orientationOfInteger, deltaSwap, twistedAntiSymmetry | matching weights (possibly negative/rational) and parity partition, not merely representation-label multiplicity |
| #1549 ClayP0RamifiedLanglandsGCT20261124 roadmap | existing direct Clay source and explicit barrier/negative control ledger | VP/VNP arithmetic-circuit family on its own source; Boolean circuit bounds cannot silently promote to algebraic bounds |
| #1291 IndexedResidualCube369NineDOFMaxCut20261120 roadmap | indexed source/faces/overlap and gauge transport donor | actual edge/object map and paid overlap; not a UGC approximation proof |

### Implemented in second pass
FiniteUniqueGamesSATExact now uses Karp21CookFiniteOccurrenceWitnessExact
to enumerate occurrence-labelled observations and recover a genuine Cook
assignment. sparseSATSound and sparseSATComplete are source-written.
This avoids allocating by max variable ID. Repeated IDs use first-label
semantics, and projection completeness follows from the existing evaluation
identity. It is exhaustive in occurrences, not a fast SAT algorithm.
Simplified dependent witness recursion to avoid fragile nested with clauses.

### Independent local checks actually executed in second pass
7/7 polynomial identities, 32/32 binary gauge cases, 4/4 MaxCut cases,
278/278 truth tables, 4 public hash digests reproduced; 1944/1944 ternary
permutation transport cases and 7320/7320 sparse formula cases including
repeated and 10^30 variable IDs. Equivalent standalone Python/SymPy checks
executed, not the exact committed script. Agda executable absent; native
kernel acceptance remains open. No claim of original standardized crypto
implementation or breakthrough.

### Revised endpoint priorities
1. Same-carrier adapters: matrix block reconstruction; weighted edge
   identity/cut with offset; occurrence-to-distinct-variable metric.
2. General signed matching polynomial: partition permutations by parity,
   preserve full products/weights, evaluate on existing signed consumer.
   Existing multiplicity defects are not by themselves permanent/determinant.
3. General finite LP slack identity and weak-duality order argument over
   existing matrix algebra; strongly polynomial algorithm is independent.
4. Original asymptotic endpoints: matrix multiplication exponent, ETH,
   Unique Games gap hardness, VP/VNP. Do not equate finite correctness with
   asymptotic upper/lower bounds. Preserve existing #1548/#1549 programme.
5. Cryptography: scheme-specific standard conformance, defensive semantics
   only; no new security conclusion from correctness.


## 2026-12-02 — consolidated original-object implementation (third cut)

This supersedes the previous *implementation* priorities, not the universal
endpoints. The following source modules are committed on #1561:

| Lane | Owner | Implemented | Remaining exact gates |
|---|---|---|---|
| Unique Games | WeightedUniqueGameKarpWeldExact | same original Fin-indexed signed Karp edges; signed weight/constant offset; edgeWeld and scoreWeld | kernel; threshold offset without assuming positivity; arbitrary alphabet weighted score; gap-hardness / UGC |
| Permanent/determinant | ParityMatchingCoordinateExact | original finite coordinate matrix; column-removal choices and parity; two rational channels; unsignedCorrect/signedCorrect vs scalar recursion | kernel; enumeration bijection to Leibniz permutations; same-subset memoization proof / native integration; arithmetic circuit lower bound independent |
| SAT | DistinctVariableSATExact | duplicate-free exact occurrence support (both membership directions), original evaluator projection, decideSound/Complete | kernel; bit-cost of dedup and search; no lower bound follows |
| ETH | ETHActualHaltingBoundaryExact | original coded machine canonical-input actual execution with polynomial cap removed; 3-CNF family; integer quantified subexponential predicate; polynomial-cap forgetful adapter | kernel; model-identification and encoding-size robustness; prove original asymptotic lower bound (stronger positive infimum separately) |
| LP | FiniteCoordinateLPDualGapExact | rational instance of existing coordinate algebra; arbitrary rectangular row action and row-times-matrix adjoint; gap identity; conditional nonnegative gap | kernel; discharge ordered-field laws from stdlib; feasibility-to-slack transport; strongly polynomial algorithm independent |
| Matrix multiplication | RecursiveStrassenCoordinateExact | actual finite matrix split/join and recursive seven-channel schedule; product/addition recurrences; reference is original multiplyMatrix | kernel; noncommutative block product proof and RankSevenCorrect inhabitant; arbitrary sizes, memory and GPU costs |

### Executed regression receipt (this cut)
The exact JavaScript main function subsequently serialized into
scripts/check_math_tier_original_object_welds.js was executed in the tool's
local V8 runtime before the GitHub write, no CI. Counts:
- 72 recursive Strassen/dense comparisons, dimensions 1,2,4,8,16,32;
  actual scalar multiplication and addition counters checked on each.
- 144 signed matching channel pairs, sizes 0..8, subset-memoized integer
  recurrence versus independent permutation/inversion enumeration.
- 8,192 graph label assignments, signed weights and equality/cut offsets.
- 768 rectangular LP cases (including zero dimensions), feasible slacks.
- 1,024 distinct-support SAT versus occurrence search comparisons, including
  repeated and large integer labels; 4 explicit negative/edge controls.
Total 10,204 cases. These are exact BigInt comparisons, not floating point
and not Agda elaboration. The deterministic LCG generator is a bounded
fixture generator (not independent random sampling; low-bit correlations
limit diversity). No claim of exhaustive arbitrary graphs, matrices or CNFs.
The new test execution is independently evidenced; earlier receipt numbers
are inherited historical ledger entries, not rerun in this cut.

### Cost and authority boundaries
For n=2^k the schedule counts 7^k scalar products and
18(7^k-4^k)/3 scalar additions/subtractions (addition recurrence checked).
No measured GPU, memory, asymptotic improvement over Strassen, or arbitrary
dimension theorem. Matching subset evaluator uses O(n 2^n) arithmetic
transitions and O(2^n) cached pairs, not polynomial-time permanent.
The native Agda matching producer currently enumerates removals, whereas the
tested executable caches by subset; their equivalence needs a native proof.
The LP nonnegative gap theorem explicitly takes ordered-field closure laws;
it is not a strongly polynomial algorithm. ETH predicate uses distinct
variable count and a single actual-halting machine across all exponents,
not occurrence count and not a leaf count.
No scheme-specific crypto work in this cut; retain existing defensive
contracts and standard conformance boundary. No crypto break claim.

### Next coherent gate
1. Kernel-check the new files against actual dependencies, repair errors.
2. Finish source-level matrix block product and noncommutative distributive
   identities; prove subset DAG evaluation equals native matching recursion.
3. Discharge ordered rational laws and threshold shift on existing graph
   verifiers; generalize weighted permutation constraints with score transport.
4. Original asymptotic endpoints remain separate; do not promote finite
   witnesses to UGC/ETH/VP-VNP or Smale #9 solutions.


## 2026-12-02 — fourth cut: reverse from original endpoint consumers

This supersedes the third-cut *finite implementation* frontier. No new
carrier framework, branch merge, CI run, or asymptotic promotion.

| Endpoint | Source-written reverse cut | Exact remaining obligation |
|---|---|---|
| Original coordinate multiplyMatrix | StrassenEndpointBlockExact: ordered bilinear entry expansion, blockProduct, sevenEqualsDense, rankSevenCorrect (30617aca) | kernel acceptance; actual general-size/padding, memory and GPU costs; no new matrix exponent claim |
| Original parity matching consumers | ParityMatchingSubsetConsumerExact: ordered keep/drop key, stepsExact, materialized rowTable, rowCorrect, channelsCorrect, permanentCorrect/determinantCorrect (2ad65726) | kernel; independent Leibniz enumeration bijection; costed reachable-state implementation |
| Weighted arbitrary-alphabet game | WeightedUniqueGameEndpointExact: same original incidence/weights, permutation chart scorePreserved/Recovered, thresholdForward/Backward, maximumForward/Backward; binary threshold with offset (78564ea5) | kernel; original nonnegative normalized gap promise/reduction and UGC hardness, not merely gauge transport |
| Primal/dual LP optimum | FiniteCoordinateLPDualGapExact: rationalOrder uses original YM productNonnegative; slackNonnegative, weakDuality, primalOptimal/dualOptimal (9c696210) | kernel; produce certificates or infeasibility/unboundedness outcomes algorithmically; strong polynomiality (arithmetic steps independent of bit size and polynomial bit-length growth) |
| ETH original actual-halting 3-CNF consumer | ETHActualHaltingBoundaryExact: Correct3SAT iff Agrees3SAT (pointwise equality to existing D.decide), equivalent obstruction formulation, WitnessedClockObstruction sufficient for NoUniformSubexponential3SAT (af67db08) | actual universal obstruction inhabitant, canonical encoding/model identification and stronger positive-rate formulation; no reverse implication from constructive negation to witnessed failure claimed |
| VP/VNP original permanent polynomial | shared matching channels are exact finite arithmetic endpoints; determinant and permanent jointly determine both channels over Q | no polynomial-size circuit follows from shared table; actual symbolic polynomial family/Leibniz bijection and universal arithmetic-circuit lower bound; Boolean lower bounds are not interchangeable |

### Executed independent reverse-endpoint regressions

The exact JS main function subsequently serialized into
scripts/check_math_tier_reverse_endpoints.js (12a8bb02) was executed in
local V8 before GitHub write. All arithmetic is exact BigInt, including
noncommutative formal-word coefficients, with deterministic xorshift
fixtures. No Agda kernel, no CI, no GPU runtime, no ETH/VP-VNP/UGC lower
bound experiment.

| Check | Passed |
|---|---:|
| Ordered block polynomial identities | 4 |
| Recursive dense products, sizes 1..16 | 100 |
| All subset states for row suffixes, including mismatched cardinality | 21,516 |
| Matching endpoints vs independent inversion/permutation enumeration | 96 |
| Weighted arbitrary-label gauge assignments, alphabets 2..5 | 31,296 |
| Threshold comparisons (four per gauge assignment) | 125,184 |
| Finite weighted maximum comparisons | 128 |
| Feasible LP competitor objective comparisons | 4,338 |
| Explicit controls | 4 |
| Total | 182,666 |

The counts are comparisons, not independent theorem proofs. LP competitor
sets are bounded integer grids with constructed complementary slack
instances. The native subset table materializes 2^n entries in each of
n+1 layers, not only cardinality-compatible subsets; its naive arithmetic
transition count is O(n^2 2^n) and lookup depth n may add bookkeeping
cost. The previous reachable subset memoizer uses O(n 2^n) transitions.
Do not transfer that latter bound to the new native table without pruning
and a cost proof. Retaining both parity channels suffices for the original
consumers, but neither an exponential table nor a parity decomposition
establishes VP=VNP or VP≠VNP.

### Highest-alpha remaining reverse cut

1. Kernel-check all source-written endpoint modules against actual imports;
   repair failures, do not represent source text as accepted proof.
2. Match original Leibniz polynomial family with a cardinality-compatible
   subset recurrence; then distinguish restricted schedule bounds from
   arbitrary arithmetic-circuit bounds.
3. Reverse from the actual ETH witness quantifiers, not merely leaf counts.
   For each correct actual-halting machine, a sufficient witnessed target
   is one positive reciprocal exponent q+1 and a failing 3-CNF for every
   proposed polynomial coefficient/degree. This target is not inhabited.
4. Reverse UGC from nonnegative normalized completeness/soundness gap and
   polynomial reduction, not maximum-score transport. Signed weights are
   useful exact geometry but not a substitute for the original promise.
5. Reverse Smale #9 from a strongly polynomial primal/dual certificate
   producer covering feasible/infeasible/unbounded inputs; optimum
   verification is now source-written, not an optimization algorithm.
6. Matrix consumer equality is source-written; do not spend further
   source work rebuilding the finite rank-seven identity before kernel
   feedback. Resource/native integration is a separate gate.


## 2026-12-02 — fifth cut: Paper9 cost-aware endpoint optimization

Source audit (actual file bodies, no inferred benchmark): PR #1546
scripts/pi_p0_valuation_midpoint.hpp blob 85f5729fc43e40463fdc5c51646e8edc26019cf8,
scripts/pi_p0_valuation_trace_dag.hpp b86386e896a3f0dc52ab063e695d52cedc304503,
Paper9HyperfabricValuationComposition20261201.json 93b915b2dd0fcf780ef8ee3e4038c862ced8fce3,
Paper9ValuationTraceDAG20261201.json 8adc69c2d2016360078d7355fcb4c6ad4ac7486a,
Paper9WholeSystemClosure20261201.md 954f36602cb1add38748e42f1f5a968882ff6e71.
PR #1559 HyperfabricDeferredProjectiveScaleExact af19dd0646eb5e5cce023504e6304737bd165309,
ModularHyperfabricCertifiedConsumerCutExact 8d00ac16b2e0e1c6dc99cba3a7ff62113c8386cf.
Cross-branch donor attribution, not imports from unmerged heads. Preserve
classical Chudnovsky/GMP, Ryser permanent inclusion-exclusion, Bareiss
fraction-free elimination, classical matrix action and support factorization
attribution; DASHI implements consumer-specific scope/receipts, not claims
of originality for those algorithms.

### Matching endpoint, not an enlarged parity table

The original absolute permanent/determinant endpoints are not projective:
if A=diag(r) B diag(c), both values scale by product(r) product(c).
The factors must be recovered for exact absolute output; if both values
are zero the scale need not be materialized. For threshold or modular
consumers use a separate paid exact guard, not an unconditional scale drop.

New MatchingDeferredFactorEndpointExact (4b802321): exact source-written
row scaling of the original matching recurrence, cachedScale, compact
permanent/determinant decoder, parity convolution and both scalar
homomorphisms. Formal column scaling, support enumeration bijection, and
selection/cost/native integration remain unproved in this module.

New scripts/check_math_tier_pi_endpoint_optimisation.js (389d456a):
support graph scan, connected bipartite components, unbalanced-component
zero result, exact row/column gcd extraction with deferred factor list,
orientation of both permutations for determinant, balanced product tree,
zero-aware sparse permanent or Gray-code Ryser, fraction-free Bareiss
determinant. The requested mode controls which consumer is evaluated.
For both endpoints the parity pair can be recovered by (p+d)/2,(p-d)/2;
do not compute determinant by an exponential permanent-style table alone.
This is an executable bounded integer prototype, not native Agda/GPU.
No prime factorization necessary for common row/column gcds; prime exponent
atlas is a candidate only where repeated factors justify the discovery cost.

Matched exact JS campaign: 1,092 consumer comparisons plus 5 explicit
controls; reachable-pair reference also compared to full-layer reference
on every n=0..8 fixture. Script executed after fetch/update preparation;
no kernel. n=8,10,12 campaign uses dense, sparse, permuted 3x3 blocks,
and large dyadic/triadic scaled inputs, deterministic xorshift fixtures.
Selected n=12 results, both endpoints:

| Family | Full-layer mults | Reachable-pair mults | Specialized mults | Reachable accumulated bits | Specialized internal tracked bits | Specialized final tracked bits |
|---|---:|---:|---:|---:|---:|---:|
| dense | 589824 | 40720 | 40325 | 37 | 66 | 66 |
| sparse | 589824 | 1998 | 2011 | 24 | 17 | 24 |
| disconnected | 589824 | 242 | 118 | 24 | 16 | 24 |
| scaled | 589824 | 43646 | 44477 | 570 | 93 | 571 |

Counters count the specified algorithmic multiplication events, not sign
operations, gcd internal work or total instructions. Widths track explicitly
instrumented accumulators/intermediates, not every transient limb or RSS;
Bareiss numerator and Ryser products are tracked, whereas pair DP tracks
accumulators. Specialized n=12 scaled also pays 270 gcd calls, 770 divisions,
144 support scans, 21 scale-tree multiplications, plus output reopen.
Dense/sparse specialized route not universally preferable. No measured
timing improvement, device or asymptotic lower-bound conclusion.
The full-layer baseline is intentionally inefficient; compare primarily
against reachable-pair, and next against optimized Ryser/Glynn, Bareiss,
sparse permanent algorithms and native implementation. For disconnected
components exponential work depends on sum of per-component costs, not
the full n, but arbitrary dense matrices remain exponential for permanent.
Do not infer VP/VNP from this structure.

### Matrix endpoint

MatrixActionDeferredProductExact (709e5ac1): directly reuses the existing
matrixProductActsAsComposition; deferredCorrect and strassenActionCorrect
source-written. If only v -> (AB)v is required, evaluate A(Bv), no dense
AB construction. Preserve order. If all entries or many repeated queries
are required, materialization may win. For square n and q dense vectors,
direct cost 2 q n^2 vs classical materialized n^3+q n^2 scalar products;
Strassen materialized 7^k+q n^2 for n=2^k, ignoring its additions/movement.
The arithmetic-only crossover is q=n (classical) or q=7^k/n^2 (Strassen).
This is classical matrix-free composition, not an improvement of omega.

Executed scripts/check_math_tier_deferred_matrix_action.js (93124d20):
525 exact integer action comparisons, 1 noncommutation control. At n=64
one vector: 8192 vs 266240 dense scalar products, no allocation of AB
in deferred arm. Counts, not latency or GPU throughput. No formal kernel.

### Remaining P0, endpoint driven

1. Kernel check both new modules and previous endpoint sources; no CI.
2. Preserve actual endpoint modes, compare native reachable pair,
   factorized sparse and specialized dense algorithms with setup, factor
   discovery, arithmetic bit complexity, retained payload and RSS, replay
   cost, and output materialization charged separately. Factorization is
   admitted only when paid; add a fail-closed independent exact receipt.
3. Prove column-scaling and balanced support-block enumeration/row-column
   parity weld. Keep row factors compact until an absolute endpoint.
   Consider certified modular reconstruction only with an independently
   justified bound and paid acquisition; do not claim general factor oracle.
4. For matrix action use existing operator composition before rank-seven
   materialization; implement native/GPU schedule only on actual consumer
   with matched output, no extra dense reconstruction unless requested.
5. For LP, retain slacks/objective bounds, producer still required; for
   UGC, exploit exact component decomposition only with normalized
   gap/weights preserved; for ETH, use actual PaidStep cost including
   failed discovery and lifts, no lower bound from restricted DAG width.
6. No claim on unresolved ETH/VP-VNP/UGC/Smale9 universal endpoints.


## 2026-12-02 — sixth cut: all five Paper9 endpoint optimizers

This is a coherent executable-reference cut, not a native/GPU release.
Reopened actual #1561 endpoint modules, #1548 RecursiveHyperfabricQuotientExact
(blob 0b8cd110d5c64cb1c47a7d9c8f20e2d1bc89834c), PNPGuardedDecisionQuotientExact
(7984b9d06b936c2e500507ea3b239ff5cc3fb34c), PNPIndexedResidualMacroTraceExact
(4cbde8904bcf3cef4ef7c3e02d91b43f7ba42f55), and actual Cook/matrix master
owners. Paper9 source fingerprints retained in fifth cut. No unmerged
branch imports or replacement of actual #1548 PaidStep physical owner.
This cut counts declared work, not its Physical witness.

### Delivered

- afd86618 / 5cb701bf: existing matching kernels extracted into
  scripts/math_tier_matching_kernels.js; original 1092 consumer cases
  and 5 controls replayed successfully, no semantic replacement.
- 360ef7f4 / 22f72254: reusable scripts/math_tier_endpoint_optimisation.js:
  * VP/VNP: original support block and common factor pipeline; exact
    identical-column multiplicity contraction; independent determinant
    duplicate-column zero; modular decoder folds factors modulo m;
    explicit absolute reopening retained. General group count product
    bound, no arbitrary permanent polynomial-time claim.
  * Matrix: ordered rectangular matrix chain DP with known query count;
    compares classical dense parenthesization against matrix-free actions.
    Supplied U,V factor checked entrywise against actual source before
    use; validation is paid (currently materializes UV), no factor discovery
    oracle. Plan selected by scalar products, not total measured runtime;
    no partial chain materialization search or Strassen/GPU runtime yet.
  * Unique Games: connected components on actual graph, spanning forest
    gauge, signed upper bounds, branch-and-bound max witness, lift and
    exact certificate coverage replay. Bound for undecided signed edge
    is max(0,w), even for self-loops. Chart transport is exact but does
    not alone prove a complexity reduction. Negative weights allowed;
    no normalized UGC hardness theorem. Worst case remains exponential.
  * LP: exact integer source/candidates, retained primal and dual slack
    vectors and objective bounds; coordinate delta updates, local feasible
    integer refinement, independent full ledger recheck; gap tolerance
    admits valid objective bracket for original rational/real LP via
    weak duality. Stalled/refused is not infeasibility/unboundedness proof.
    No general strongly polynomial LP producer; integer unit moves can
    stall or scale with magnitudes.
  * ETH/PvNP: exact canonical signed-literal CNF residuals (unit
    propagation, duplicate/tautological clause reduction, component split,
    DPLL branching); exact string keys, witness lift and source evaluation;
    bounded key/witness logical character payload and entry cap. Cache
    shared across different original formulas only after canonical
    residual equality. No general UNSAT proof exporter yet: UNSAT
    decisions depend on the algorithm, independently checked on fixtures.
    No ETH/PvNP inference or actual machine-clock bound.
- 8ed85e2e: EndpointResidualConsumerWeldExact source-written original
  Cook substitution/project/lift/decision congruence, weighted score
  append/upper fold/component maximum, rational LP row/column slack
  and objective update identities, using existing owners. Not a formal
  extraction or kernel proof of JS. Matching grouped/support/modular
  proof, canonical CNF normalization and costed implementation refinement
  remain separate. Existing matrix action theorem reused, not re-proved.

### Executed receipts

scripts/check_math_tier_endpoint_optimisation.js at 1bc334e7 executed in
local V8 against fetched exact library source before test commit; 4448
counted comparisons/controls. Matching 433 (including structured 24x24),
modular 1296, rectangular chain 720, game maxima and certificate 96,
LP delta updates 1024, LP bounds/refinement 129, SAT 616, controls 134.
Source-bound matching tests against reachablePair, game against exhaustive
assignments, LP updates against fresh computation, SAT against exhaustive
truth assignments. Deterministic xorshift fixtures, not arbitrary inputs.
24 equal-column matrix: 24 nonterminal states, 48 counted recurrence
multiplications, absolute permanent 104 bits, determinant zero. Note
the all-2 matrix has extracted row factors; cost includes setup and
reopening not covered by 48 recurrence multiplications.
Factored matrix 16x2 x 2x16: action 64 scalar products vs dense action
256, plan's full materialization candidate 768; validation/planning/
first action declared work 1025. Do not hide validation.
Game selected q=4 n=6 fixture: 4096 possible assignments, 34 branch
nodes across two components, 533 declared work including replay.
LP one-variable fixture max 2x, 0<=x<=9, y=2: gap 18 -> 0 after 9
refinement rounds (266 declared work); not strongly polynomial.

scripts/check_math_tier_endpoint_amortization.js e820551b: executed
128 queries per arm, alternating fixed satisfiable/unsatisfiable
residuals with changing forced source observations, and 2 graph
certificate controls (valid replay and missing branch rejection).
Same solver and canonicalization in all arms. All decisions match.

| cache entry cap | Declared work | residual states | hits | retained entries | key chars | witness chars |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 34880 | 256 | 0 | 0 | 0 | 0 |
| 1 | 31540 | 193 | 63 | 1 | 13 | 4 |
| 16 | 15535 | 4 | 126 | 4 | 72 | 17 |
| 4096 | 15535 | 4 | 126 | 4 | 72 | 17 |

Declared ledger fields discovery/apply/lift/audit/failed correspond to
#1548 PaidStep names, but units are mixed instrumented counters, not
measured instructions, time, bytes or bit cost. Sorting, allocations,
map overhead, repeated scans, BigInt operations, verification and
transient peak residency require calibrated native measurement. Key
and witness character caps are not process RSS bounds. This structured
amortization fixture does not imply general SAT speedup.

### Acceptance and next reverse endpoint gates

1. Run Agda kernel against actual source import roots; fix source errors.
   No CI or native/GPU execution in this cut. JS is exact integer reference
   implementation; no new Python semantics. Retain previous failures.
2. Weld grouped column multiplicity, column factors and support partitions
   to original Leibniz permutation family; exact modular consumer bound
   only where original endpoint requires reconstruction. Benchmark against
   classical Ryser/Glynn, fraction-free and sparse reference methods.
3. Use actual dashiCORE native GPU operator/graph primitives where
   appropriate; separate transfer, setup, allocation, selected arithmetic,
   trace retention and full output reconstruction. Retain correct ordered
   source; compare optimized native baselines, not only naive full layer.
4. For Unique Games, formal per-edge partial bounds, component witness
   assembly and branch certificate replay; normalized nonnegative gap
   reduction remains unpaid. For LP, exact rational candidate/ray/
   infeasibility certificate producers, more than integer coordinate
   refinement; strongly polynomial complexity remains unpaid.
5. SAT: actual canonicalization and residual cache correctness transport
   to Cook, explicit UNSAT proof DAG and version-bound cache keys if
   extending beyond immutable pure CNF, actual paid machine-clock and
   discovery/apply/lift/audit/failed receipts, native memory bounds.
   Keep #1548/#1560 original endpoints. No universal obstruction follows.
6. Attribution: classical identical-column permanent recurrence, matrix
   chain DP, low-rank actions, weighted branch-and-bound, LP weak duality,
   DPLL/component caching are prior art; DASHI/JMD distinction preserved,
   Paper9 provides endpoint selection, factor/reopen and cost discipline.


## Seventh cut — native CPU weld and return to the original screenshot

The original user request was to implement missing subjects from the 25-item
math/cryptography tier-list image, not to keep optimizing pi or replace all
existing research programmes. Reinspected the actual image and current PR
heads. Pi is a donor, not a 26th screenshot topic. Its source costs and
consumer semantics are kept separate from the open mathematical endpoints.

### Native implementation and acceptance
Place domain kernels under fracdash-impl/native, following the existing
#1560 native README/continuation boundary. dashiCORE master README explicitly
keeps domain-specific algorithms outside its foundational substrate. No
unmerged header dependency or replacement of FRACDASH machine semantics.

- math_tier_endpoint.hpp: GMP exact integers, row/column factor extraction,
  identical-column multiplicity permanent, deferred absolute/modular reopening,
  guarded Bareiss determinant, ordered rectangular matrix-free action,
  connected weighted game branch-and-bound, retained LP slacks and exact
  objective audit, exact canonical CNF DPLL cache with bounded logical
  key/witness payload and source assignment lift. Reusable namespaced header.
- math_tier_native.cpp and check_math_tier_endpoint.cpp: independent bounded
  smoke/differential referees. Compile from fracdash-impl/native:
  g++ -std=c++20 -O2 -Wall -Wextra -Werror math_tier_native.cpp -lgmpxx -lgmp -o /tmp/math-tier-smoke
  timeout 90s /tmp/math-tier-smoke
  g++ -std=c++20 -O2 -Wall -Wextra -Werror check_math_tier_endpoint.cpp -lgmpxx -lgmp -o /tmp/math-tier-diff
  timeout 90s /tmp/math-tier-diff
- Executed exact blob-matched local source; 165 smoke and 1667 differential
  checks (1832 total), current header differential ASan/UBSan PASS.
  Receipt scripts/receipts/math_tier_native_endpoint_20261202.json.
- Same 128 repeated residual queries: cold 13440 vs cached 6760 declared
  work, 128 vs 2 residual states, 126 hits, 47 retained logical characters.
  Different fixture and instrumented units from JS campaign: do not combine
  percentages or interpret as native timing or actual physical clock.
- Native first cut is narrower than JS reference. No native matching
  support partition, Ryser selector, matrix chain planner, validated factor
  discovery, weighted-game gauge/certificate exporter, LP general optimizer,
  SAT component contraction or UNSAT proof exporter yet. Native recursive
  calls and unbounded matching memo have no production resource guarantee.
  SAT logical payload caps are not process memory limits. No actual
  dashiCORE/Vulkan integration, no GPU performance, no Agda kernel or CI.
  No formal equivalence of C++ code to Agda yet. No general result inferred.

### Return to 25 original subjects: ownership not duplication

Six mathematics topics advanced here: P vs NP, ETH, matrix multiplication,
Smale #9, Unique Games, VP/VNP. These now have finite proof sources and
executable exact CPU reference paths; original asymptotic endpoints still
unpaid. Do not treat permanent vs determinant as mere inequality of
functions or rank-seven correctness as a new exponent result.

Eight other mathematical subjects retain original owners:
RH #1533 current f2398bfa (open); NS/Hodge/BSD #1551 127b135c
(open, #1541 is closed 37b21837, not assumed merged); YM #1536 133c2e98 and
#1444 06cf3007 (open); Collatz Syracuse owner, Goldbach formal objects and
machine reduction, twin-prime six-wheel owner. This is a PR metadata and
earlier-source ownership crosswalk, not a fresh kernel audit of all eight.
Global termination, prime infinitude and original Clay analytic/cycle/
arithmetic endpoints remain open in this ledger.

Eleven cryptography subjects: factoring, ECC, SHA-256, AES, lattices,
code-based, SHA-3, ChaCha20, pairings, isogenies, HAWK.
Existing RSA/Shor/lattice programme #1559 current 05108bb9; original
profiles and arithmetic owners in first table. Standard-specific public
conformance still not established by generic contracts. Narrow P0 audit:
SHA-256/SHA-3 standard digest validation beyond two fixtures; AES/ChaCha20
existing implementation/verification status; code-based KEM and HAWK
standard/public specification correctness; pairing and isogeny mathematical
morphisms and defensive protocol validation. No cryptanalytic implementation,
security break, or inference from faster finite arithmetic. Screenshot's
severity ranks are not mathematical implications or a verified threat model.

### Stop expanding generic infrastructure

P0 next: audit actual original endpoint/standard sources and reconcile
remaining gaps by topic; reuse #1548 (72d8342f) and #1549 (8c1091c4)
for universal costs/obstructions, #1560 (d3eb8db7) for actual computation
and continuation, and #1559 for bounded recovery. New native cut is a
usable reference, not a reason to keep building standalone optimizers.
Prioritize actual source-written original theorem/certificate obligations
and proof acceptance; native/GPU integration only where it serves an
original endpoint. Original screenshot coverage is not solved-problem
count. Classical algorithm attribution and DASHI/JMD distinction preserved.


## Eighth cut — return to original mathematical endpoints and public correctness

Reopened #1561 head e707b9d369521aee9852ac142df8f14ef1acc3c6 and actual
existing owners: FiniteCoordinateLPDualGapExact blob 8ecbfad6,
WeightedUniqueGameEndpointExact 24847692, TopTenCryptoBlueTeamProfilesExact
3da280db, MathTierPrimitiveContractsExact 24d94623, master NS
NSTriadKNOutputRelocationAffineFarkasDecision e4cf1dca. The latter is a
specific affine ansatz receipt, not a general LP solver. Master searches
for FourierMotzkin, HAWK, McEliece, Keccak did not identify actual named
scheme producers; search absence is not proof of absence across all branches.

### Smale #9: original outcome producer, not another slack optimizer

Native exact rational GMP Fourier–Motzkin certificate producer:
fracdash-impl/native/lp_certificate_exact.hpp d4ee3b4d, tested blob
694fc2d8574e8ed4e8d18ff02bcc8752a8ba45b9.
Referee check_lp_certificate.cpp cbc6bcff, tested blob
19cd384200eb2b83e02c9649f427693315b5d1c3.
Both blob hashes verified by local git hash-object and connector fetch.
Canonical GMP rational inputs assumed. Original max c^T x, Ax<=b,x>=0:
produce primal infeasibility via nonnegative row multipliers (including
nonnegativity constraints); project multiplier to original source rows
and check A^T y>=0, b^T y<0. For feasible primal, solve simultaneous
primal/dual feasibility and equal objectives; if this fails search
recession direction with c^T d>=1. Every non-unresolved result is
independently checked against original A,b,c, not just reduced rows.
Budget exhaustion is unresolved. The row cap is not an RSS or bit-time
bound; coefficient growth, provenance width and recursive depth can be
large; no strongly polynomial complexity or formal completeness claim.

Executed local:
g++ -std=c++20 -O2 -Wall -Wextra -Werror check_lp_certificate.cpp -lgmpxx -lgmp
and -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer; both
timeout 90s runs PASS 521 optimal (including exact fractional, 2D and
zero-dimensional cases), 82 infeasible, 82 unbounded, 2 controls = 687.
Initial compile failed two misleading-indentation warnings; fixed before
tested commit. No CI or Agda kernel execution.
FiniteLPCertificateAlternativesExact b03154de uses original weak duality
with zero objective/RHS to refute feasible points given Farkas multipliers,
and refute dual feasible points given improving rays. Source-written only;
explicit ray path, FME total correctness and strongly polynomial producer
remain separate gates. Prior art Fourier (1827), Motzkin (1936), Farkas
(1902), classical LP duality; not DASHI originals.

### Unique Games: original normalized gap, not signed score alone

UniqueGameNormalizedGapExact a7993875/840d92e3 retains nonnegative weights,
positive total weight, low<high fraction with positive denominator, and
cross-multiplied completeness/soundness. Source-written gauge transport
preserves weight and threshold witnesses; original gap-hardness reduction
not provided. Independent finite binary two-edge tests 9600 score/gap
comparisons, 16 zero-total fixtures excluded, executed local V8 before
serialization in scripts/check_unique_game_normalized_gap.js 15e55377.
Khot (2002) attribution retained. No arbitrary alphabet hardness inference
from this binary regression or previous signed score transport.

### Public cryptographic correctness — actual provider and scope

Public test runner scripts/check_math_tier_public_crypto.js a53375e5;
tested blob 1f1a641b48cd99671843a2157d695b154347356d verified after commit.
Executed Node v22.16.0 / OpenSSL 3.0.16: 60 checks, including 42 SHA-256/
SHA3-256 known-answer and chunked comparisons (empty, abc, million a),
6 AES block encrypt/decrypt checks (128/192/256), 6 AES-GCM and 6
ChaCha20-Poly1305 checks (expected ciphertext/tag, round trip, tampered
tag/ciphertext/AAD rejection). Uses public fixed keys only. This validates
selected fixtures of the installed provider, NOT DASHI primitive
implementations, formal security, full CAVP/CMVP validation, side-channel
resistance or cryptanalysis. ECB only used as a public single-block test,
not recommended as application encryption.
References: https://csrc.nist.gov/projects/cryptographic-standards-and-guidelines/example-values
https://csrc.nist.gov/projects/cryptographic-algorithm-validation-program/secure-hashing
https://di-mgt.com.au/sha_testvectors.html (digest transcription)
https://csrc.nist.gov/pubs/fips/197/final
https://boringssl.googlesource.com/boringssl/+/e8c862cf1421/crypto/cipher/test/aes_128_gcm_tests.txt
https://datatracker.ietf.org/doc/html/rfc8439#section-2.8.2
FIPS 197 original Appendix C public AES vectors; updated FIPS 197 standard
(2023) retained as authority. Do not silently call SHA3 Keccak-256.

### Remaining original endpoints, not optimizer proliferation

P0: VP/VNP actual symbolic polynomial family and arithmetic circuit
obstruction (existing #1549 roadmap, not interchangeable with #1548
Boolean budgets); ETH actual uniform halting-clock obstruction; UGC
normalized promise reduction; Smale #9 strongly polynomial certificate
production. Exact LP producer is a baseline, not the required bound.
Matrix multiplication: improved general exponent remains separate from
existing rank-seven proof and matrix-free consumers. Other open Clay
and prime/Collatz subjects retain own PRs; no new audit of all those
proofs in this cut. Crypto: original scheme-specific code-based KEM,
HAWK, pairing, isogeny and existing RSA/ECC/lattice conformance still
require actual source adapters; four public library families tested, not
general DASHI implementation. No cryptographic security-break claim.
No GPU, CI or Agda kernel run; all proof sources require kernel acceptance.
No generic framework added. Attribution and DASHI/JMD distinction retained.
