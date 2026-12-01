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
