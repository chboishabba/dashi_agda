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
