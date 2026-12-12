# Continuation-relative determinisation — second cut, 2026-12-02

## Controlling endpoint (do not drift)
Origin: the Chomsky hierarchy reel, NFA subset determinisation L(N)=L(D), pushdown distinction, deterministic vs nondeterministic linear-bounded machines, Savitch midpoint reachability, Kuroda's first LBA question. Preserve the four distinct language classes REG ⊊ CF ⊊ CS ⊊ RE; deterministic/nondeterministic equality for finite automata; deterministic PDA languages strictly contained in CFL; deterministic vs nondeterministic linear space open; deterministic/nondeterministic Turing recognisers same RE languages (resource differences separate). No claim geometry erases these distinctions. The endpoint is ordinary DSPACE(n)=NSPACE(n), not a compression benchmark, universal halting oracle or P=NP. L=NL is a stronger sufficient route via implicit configuration graph simulation; not claimed equivalent. Paper9 midpoint optimisation, PNP observation contraction and LILA memory are donors/secondary transfer targets only.

## Reaudit at parent 4db1ae495a9b769bb1a2222178912fd5e20cf072
- Existing HyperfabricBoundedMidpointReachabilityExact (4bec1559eb4a24f044ecf6ccdebe89587a6d95ec) gives bounded tape, midpoint split/join and supplied finite enumeration decider; formal enumeration/cycle removal/physical stack still open.
- HyperfabricIndexedDecisionQuotientExact (ac387745c5f20ab8bed85b74a8c224f3df533729) and HyperfabricFiniteNetworkCertificateExact (b8244d8d9608cac0de8928a59a3fe2d7c0d89462) own deterministic path quotient and negative closed-region checking; the latter materialises a candidate list. Do not duplicate them or promote deterministic orbit to branching.
- FutureObservationLanguageQuotientExact (596e5e90c3368e85dd623409352e5451332f6870) supplies LogicalIff/future semantics; #1548 72d8342f97edb0dc5dc8327f948c349b68a1f018 FutureObservationExecutionAdapterExact not present at #1560 parent; relational specialization directly reuses ReachIn with explicit lifts, not a claim of importing unavailable file. Section57 observation basis, Section65 literal tape, Section88 semiring readout remain donors.
- Classical subset construction, relational homomorphism and back-lifting, finite reachability ranking and inductive exclusion are prior art (Rabin and Scott 1959; Floyd 1967; Savitch 1970; Kuroda 1964; Immerman/Szelepcsényi). JMD/meta-introspector source architecture remains separate from DASHI existing owners, Johl Brown research direction and agent-assisted integration. No new priority or external theorem admission.

## Implemented whole cut
1. Formal predicate subset construction: original NFA path semantics iff deterministic set update; sameLanguage theorem. This is the original reel's regular endpoint, not a claim that predicate evaluation is free or that PDA determinisation works.
2. BranchingQuotient: project every original edge, lift every coarse edge from EACH fine source. Exact path length and target readout both ways. No full fine history required for a target decision. Runtime verifier compares fine and coarse successors by repeated bounded scans, not cached sets; candidate key and coarse evaluator supplied, no uniform acquisition claimed.
3. Terminal.RankedDecision: mark goal positive; every negative edge stays negative; each positive non-goal has one enabled positive edge to strictly smaller natural rank. Structural proof returns actual ReachIn and exclusion on original machine. Exact eventual reachability verdict from mark. This is strictly weaker than all-edge quotienting and does not preserve arbitrary path, exact horizon or path count. Shortest path or bounded-horizon endpoint is not inferred. Proof terms may retain paths; runtime only reads mark after admission.
4. Executable diagnostic checks all finite configurations and slots with a streaming register loop, using formula candidates on literal bounded binary tape. No history, table, memo, residual stack or certificate array in structured admission. Candidate functions are supplied, not acquired; enumerating all configurations may be exponential in tape length. Dense BFS reference and dense candidates used only in small differential controls, excluded from claimed streaming model. Coarse Savitch uses only supplied coarse graph after validation. JS arrays/host memory/actual machine overhead not measured; fixed register ledger excludes graph/key/rank implementation scratch, interpreter, work counter. These costs must be paid in a native implementation. The formula families use fixed local rules and bounded-width arithmetic; no universal rank evaluator is assumed.

## Executed V8 receipt
```json
{
  "graphChecks": 12912,
  "rankChecks": 4176,
  "subsetChecks": 126976,
  "quotientChecks": 36,
  "negativeControls": 7,
  "capRefusals": 4,
  "structured": [
    {
      "L": 1,
      "variant": "quotient",
      "N": 6,
      "rankVerificationWork": 18,
      "registerBits": 22,
      "quotient": true,
      "quotientWork": 50
    },
    {
      "L": 1,
      "variant": "rank-only",
      "N": 6,
      "rankVerificationWork": 18,
      "registerBits": 22,
      "quotient": false,
      "quotientWork": 8
    },
    {
      "L": 2,
      "variant": "quotient",
      "N": 24,
      "rankVerificationWork": 72,
      "registerBits": 30,
      "quotient": true,
      "quotientWork": 200
    },
    {
      "L": 2,
      "variant": "rank-only",
      "N": 24,
      "rankVerificationWork": 72,
      "registerBits": 30,
      "quotient": false,
      "quotientWork": 10
    },
    {
      "L": 4,
      "variant": "quotient",
      "N": 192,
      "rankVerificationWork": 576,
      "registerBits": 42,
      "quotient": true,
      "quotientWork": 1600
    },
    {
      "L": 4,
      "variant": "rank-only",
      "N": 192,
      "rankVerificationWork": 576,
      "registerBits": 42,
      "quotient": false,
      "quotientWork": 10
    },
    {
      "L": 6,
      "variant": "quotient",
      "N": 1152,
      "rankVerificationWork": 3456,
      "registerBits": 54,
      "quotient": true,
      "quotientWork": 9600
    },
    {
      "L": 6,
      "variant": "rank-only",
      "N": 1152,
      "rankVerificationWork": 3456,
      "registerBits": 54,
      "quotient": false,
      "quotientWork": 10
    },
    {
      "L": 8,
      "variant": "quotient",
      "N": 6144,
      "rankVerificationWork": 18432,
      "registerBits": 62,
      "quotient": true,
      "quotientWork": 51200
    },
    {
      "L": 8,
      "variant": "rank-only",
      "N": 6144,
      "rankVerificationWork": 18432,
      "registerBits": 62,
      "quotient": false,
      "quotientWork": 10
    },
    {
      "L": 10,
      "variant": "quotient",
      "N": 30720,
      "rankVerificationWork": 92160,
      "registerBits": 70,
      "quotient": true,
      "quotientWork": 256000
    },
    {
      "L": 10,
      "variant": "rank-only",
      "N": 30720,
      "rankVerificationWork": 92160,
      "registerBits": 70,
      "quotient": false,
      "quotientWork": 10
    }
  ],
  "acquisitionChecks": 48,
  "acquisitions": [
    {
      "L": 2,
      "name": "quotient",
      "N": 24,
      "status": "CERTIFIED",
      "work": 1329,
      "trials": 121,
      "descriptor": {
        "mask": 3,
        "a": 1,
        "b": 0,
        "h": 0
      },
      "registerBits": 39
    },
    {
      "L": 2,
      "name": "rank-only",
      "N": 24,
      "status": "CERTIFIED",
      "work": 1539,
      "trials": 127,
      "descriptor": {
        "mask": 3,
        "a": 2,
        "b": -1,
        "h": 0
      },
      "registerBits": 39
    },
    {
      "L": 2,
      "name": "head-sweep",
      "N": 24,
      "status": "CERTIFIED",
      "work": 2002,
      "trials": 129,
      "descriptor": {
        "mask": 3,
        "a": 2,
        "b": -1,
        "h": 2
      },
      "registerBits": 39
    },
    {
      "L": 4,
      "name": "quotient",
      "N": 192,
      "status": "CERTIFIED",
      "work": 8964,
      "trials": 121,
      "descriptor": {
        "mask": 3,
        "a": 1,
        "b": 0,
        "h": 0
      },
      "registerBits": 51
    },
    {
      "L": 4,
      "name": "rank-only",
      "N": 192,
      "status": "CERTIFIED",
      "work": 9438,
      "trials": 127,
      "descriptor": {
        "mask": 3,
        "a": 2,
        "b": -1,
        "h": 0
      },
      "registerBits": 51
    },
    {
      "L": 4,
      "name": "head-sweep",
      "N": 192,
      "status": "CERTIFIED",
      "work": 14854,
      "trials": 129,
      "descriptor": {
        "mask": 3,
        "a": 2,
        "b": -1,
        "h": 2
      },
      "registerBits": 51
    },
    {
      "L": 8,
      "name": "quotient",
      "N": 6144,
      "status": "CERTIFIED",
      "work": 283488,
      "trials": 121,
      "descriptor": {
        "mask": 3,
        "a": 1,
        "b": 0,
        "h": 0
      },
      "registerBits": 71
    },
    {
      "L": 8,
      "name": "rank-only",
      "N": 6144,
      "status": "CERTIFIED",
      "work": 294426,
      "trials": 127,
      "descriptor": {
        "mask": 3,
        "a": 2,
        "b": -1,
        "h": 0
      },
      "registerBits": 71
    },
    {
      "L": 8,
      "name": "head-sweep",
      "N": 6144,
      "status": "CERTIFIED",
      "work": 481846,
      "trials": 129,
      "descriptor": {
        "mask": 3,
        "a": 2,
        "b": -1,
        "h": 2
      },
      "registerBits": 71
    },
    {
      "L": 10,
      "name": "quotient",
      "N": 30720,
      "status": "CERTIFIED",
      "work": 1421856,
      "trials": 121,
      "descriptor": {
        "mask": 3,
        "a": 1,
        "b": 0,
        "h": 0
      },
      "registerBits": 79
    },
    {
      "L": 10,
      "name": "rank-only",
      "N": 30720,
      "status": "CERTIFIED",
      "work": 1477338,
      "trials": 127,
      "descriptor": {
        "mask": 3,
        "a": 2,
        "b": -1,
        "h": 0
      },
      "registerBits": 79
    },
    {
      "L": 10,
      "name": "head-sweep",
      "N": 30720,
      "status": "CERTIFIED",
      "work": 2424118,
      "trials": 129,
      "descriptor": {
        "mask": 3,
        "a": 2,
        "b": -1,
        "h": 2
      },
      "registerBits": 79
    }
  ],
  "familyRefusal": {
    "status": "UNKNOWN",
    "reason": "family-exhausted",
    "work": 14688,
    "trials": 288
  },
  "budgetRefusal": {
    "status": "UNKNOWN",
    "reason": "budget",
    "work": 2,
    "trials": 1
  }
}
```
Exhaustive binary 2-state NFAs, directed graphs up to three vertices and all targets; independent dense reference for small tape controls; larger tape controls validate all local obligations and use known control verdicts. Strong quotient fails in rank-only family while rank decision succeeds; false accepting loop, false rejecting goal, nonclosed negative, out-of-range rank, observation/horizon collisions and cap refusals retained. No kernel or CI run; no native physical space claim.

## Reverse solve: exact space gates
A. Preserve NFA exactness (done source/finite test). PDA separation control remains classical reference; add literal stack adapter only if needed for original endpoint, not another programme.
B. Complete bounded tape enumeration, decidable edge, configuration count, cycle elimination, original accept equivalence, kernel acceptance. Existing midpoint source does not yet pay these.
C. If a supplied quotient has r-bit key, coarse adjacency/goal computed in reusable O(n) scratch independent of recursive stack, and key/admission fits O(n), then ordinary Savitch uses O(n+r²) workspace. r=O(sqrt(n)) suffices, not necessary. A deterministic functional quotient can use a bounded orbit with O(r) counter. No claim every bounded nondeterministic machine admits a small quotient. A directed chain with target at its end needs all distinct remaining distances for exact bounded-horizon quotient; terminal-only rank can still be simple.
D. A rank/mark evaluator of O(n) workspace and O(n)-bit rank gives target-only admission by streaming all configurations/edges in O(n) reusable workspace for fixed machine. For a finite graph such certificates exist semantically (mark actual reachability, rank shortest distance), but acquiring/evaluating them at the stated cost is the hard part. Enumerating arbitrary truth tables needs exponential storage; storing a certificate on an uncharged external tape is invalid. Searching a uniform bounded-description family with bounded workspace is sound but may refuse. Do not assert a universal family or circular reachability oracle. Deterministic verification of a supplied candidate is not deterministic discovery.
E. Next: use existing PNP invariant span and signed residual generators to enumerate actual compact candidate formulas within charged workspace, prove a uniform family-specific completeness theorem, test hard branching/large-width cases and independent reference. Separate constructive source, local execution, bit-machine proof and universal statement. Native packed loop and original machine simulation still needed, 90s checkpointed campaigns, explicit UNKNOWN. No new Python semantics or CI.
F. Universal endpoint: O(n) ordinary deterministic workspace for arbitrary fixed nondeterministic LBA, including acquisition or a different direct evaluator. Neither rank verifier nor compact quotient proves this. Keep rejecting controls and alternative approaches (recomputation/inductive counting with actual deterministic bounds). No transfer promotion into PNP or Paper9 without original resource proof.

## Compact candidate acquisition (executed follow-through)
Enumerate 288 fixed descriptors: control mark mask (8), rank constant (4), scanned-bit coefficient (-1,0,1), head-distance coefficient (0,1,2). Rank is zero on non-active control states; for positive active control it is a+b*scanned+h*(L-1-head). The descriptor itself needs nine bits; verifier reuses local registers; cap charged across all rejected candidates, no hidden candidate table. This is actual search in a specific bounded formula family, not supplied-certificate verification alone. All 12 combinations of four widths and three machines (quotient, rank-only, head-sweep) admitted and independently rechecked; reference is forward BFS at selected seeds. General directed graph mark comparisons now use a separate forward reachability oracle instead of comparing a distance-derived mark to the same distance array. The head-sweep uses literal unit right moves with endmarker acceptance, positive progress can require O(L) steps; both nondeterministic dead branches and write/stay steps preserved. A machine whose same control has accepting and rejecting states depending on scanned data cannot be represented by the control-only mark family: exhaustive descriptor search correctly returns UNKNOWN, as does the cap. Do not call family exhaustion rejection or infer Kuroda. Fixed-size formula evaluator plus enumeration over all configurations gives O(L) logical workspace for these specific families, subject to native bit-machine realization. Candidate family completeness for arbitrary L is still a formal obligation, though displayed explicit formulas can be proved by local case splits. Next generalize candidate mark to observed coordinate/normal support using #1548 and prove cost and family-specific completeness; preserve the original LBA endpoint and avoid unbounded heuristic enumeration.


## Third cut: observation-relative rank-free peeling
See [HyperfabricObservationPeeling20261202.md](HyperfabricObservationPeeling20261202.md). Same original LBA/Kuroda endpoint; grow certified acceptance classes and check closed complement without keeping a rank table. Acquisition and physical bit-space boundaries retained.
