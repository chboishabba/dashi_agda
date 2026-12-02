# Bounded branching reachability and Savitch space — 2026-12-02

Scope: PR #1560, not a new carrier. Classical Savitch 1970, Kuroda 1964, subset construction, Immerman–Szelepcsényi counting (nondeterministic complement), and ordinary graph/space algorithms retain attribution. JMD/meta-introspector architecture remains separately attributed from DASHI, Johl Brown's research direction, and agent-assisted implementation. No claim of resolving L=NL, Kuroda, or P vs NP.

## Recovered actual owners
- #1560 dd1684de853e8064fac03153e28afa53f180b3b1: HyperfabricBalancedTapeUniversalityExact, HyperfabricUniversalHistoryExact, HyperfabricNetworkDecidabilityExact, HyperfabricIndexedDecisionQuotientExact. The latter two use a deterministic step; do not silently equate them to branching reachability.
- StandardSingleTapeMachineExact blob 91b5f6c59665823277964eded243bf88178137eb: literal transition payload. SpectralReachabilityComplexityExact blob f45b225187268cd9183da4c9dfe6b43a57e6f4b0: relational ReachIn. Both directly imported.
- #1548 72d8342f97edb0dc5dc8327f948c349b68a1f018 Sections57/65/80/88, FutureObservationExecutionAdapterExact: bidirectional enabled edge and future-language transport (actual source inspected); generic quotient acquisition not free.
- #1559 b556fa2ea3286e085a965c4ccfbaf382b6fbb056 ModularHyperfabricMemoizedConsumerExact: exact materialized graph fold, not small working space. #1546 a5dcd5a4921a2eb540db68019ba4e9fac42802bb Paper9WholeSystemClosure: midpoint/valuation/replay scheduler donor, not Boolean factor cancellation.

## First coherent cut
HyperfabricBoundedMidpointReachabilityExact: fixed positive tape length, literal standard transition payload, reject boundary crossing, branching rules with membership. Reuse ReachIn; exact concatenation/split, reflexive padding and erasure, midpoint decision with supplied complete enumeration and decidable edges. These are source-written, not kernel checked. The complete Fin/Vec configuration enumerator, literal machine edge decision and global simple-path/cycle removal bound remain to be instantiated formally; solve returns proof terms, not a space-costed erased machine.

Runtime diagnostic (scripts/check_hyperfabric_bounded_midpoint_20261202.js): finite directed graphs and implicit binary bounded tape machine, independent layered reachability reference, recursive memo, explicit full stack and parent-endpoint reopening stack, exact raw/sparse XOR frame code, cap refusal, finite quotient with checked target and all successor-class equality. Recompute endpoints by scanning ancestor midpoint+phase; no hidden endpoint array. Delta positions are chosen only if shorter than raw. Full mode now reads its immediate parent endpoints without ancestor scans; packed modes reconstruct by scanning the active stack. This distinguishes the explicit time-space tradeoff, but diagnostic operation counts are not a physical time benchmark. Source uses BigInt for packed frame tokens. Logical model charges payload, length tags, root endpoints, scratch allowance and counters; array/BigInt runtime allocation, garbage collector, JS number limits, graph/quotient construction, edge evaluator workspace and host memory are NOT covered. Peak results are not physical RSS, nor universal asymptotics. Counters for experimental operations are diagnostic, not part of an asymptotic machine; arbitrary-size counters must be streamed/saturated or separately charged. Test input sizes intentionally tiny.

Executed exact JS V8 campaign (updated high-bit RNG, full baseline, structured controls):
```json
{
  "checks": 56328,
  "codecChecks": 43688,
  "graphQueries": 14022,
  "machineQueries": 60,
  "quotientChecks": 194,
  "capRefusals": 1,
  "peaks": {
    "full": 91,
    "mid": 79,
    "delta": 79
  },
  "payloads": {
    "full": 39,
    "mid": 18,
    "delta": 18
  },
  "midPeakReducedQueries": 30,
  "deltaPeakReducedQueries": 0,
  "denseFallbackBits": 26,
  "structured": [
    {
      "name": "implicit short chain",
      "N": 256,
      "k": 4,
      "full": {
        "peak": 184,
        "payload": 100,
        "steps": 66,
        "scans": 0
      },
      "mid": {
        "peak": 140,
        "payload": 40,
        "steps": 246,
        "scans": 180
      },
      "delta": {
        "peak": 127,
        "payload": 27,
        "steps": 246,
        "scans": 180
      }
    },
    {
      "name": "implicit short chain",
      "N": 4096,
      "k": 4,
      "full": {
        "peak": 264,
        "payload": 148,
        "steps": 66,
        "scans": 0
      },
      "mid": {
        "peak": 188,
        "payload": 56,
        "steps": 246,
        "scans": 180
      },
      "delta": {
        "peak": 160,
        "payload": 28,
        "steps": 246,
        "scans": 180
      }
    },
    {
      "name": "implicit short chain",
      "N": 65536,
      "k": 4,
      "full": {
        "peak": 344,
        "payload": 196,
        "steps": 66,
        "scans": 0
      },
      "mid": {
        "peak": 240,
        "payload": 72,
        "steps": 246,
        "scans": 180
      },
      "delta": {
        "peak": 200,
        "payload": 32,
        "steps": 246,
        "scans": 180
      }
    },
    {
      "name": "8-cell bounded binary tape",
      "N": 4096,
      "k": 4,
      "full": {
        "peak": 264,
        "payload": 148,
        "steps": 62,
        "scans": 0
      },
      "mid": {
        "peak": 188,
        "payload": 56,
        "steps": 228,
        "scans": 166
      },
      "delta": {
        "peak": 156,
        "payload": 24,
        "steps": 228,
        "scans": 166
      }
    }
  ]
}
```
Independent reference covers finite depth, not unbounded reachability unless depth suffices for finite graph. No CI, Agda or Lean kernel run. Tests are not a proof of space complexity.

## Endpoint reverse solve / gates
P0 (source cut): bounded branching and midpoint equivalence; compile and repair kernel; discharge finite enumeration, decidable membership, acceptance-target and cycle-removal bound on actual Fin/Vec machine.
P1: use FutureObservationExecutionAdapterExact (or transport on actual branching relation) for target-preserving quotient, prove finite exact successor-lift criterion and preserve original witness. Current explicit finite quotient only a diagnostic; avoid dense acquisition for general machine.
P2: establish explicit bit-machine stack layout, bounded iterators (no exponential table), exact parent reopening and control correspondence. For fixed machine with n tape cells N <= |Q| n |Gamma|^n, w=ceil(log2 N)=O(n). Each midpoint needs w bits in raw mode; depth O(w); saving endpoints only changes constant. The implementation has not established an O(n) scheduler. Charge index, decoder, enumeration, edge test, scratch and live allocator state; no free Nat, BigInt, memo cache, certificate stream or catalytic memory.
P3: structured sufficient-key quotient, sparse residual stack, shared DAG with eviction and recomputation; donor from #1548 Section57 and #1546 trace scheduling. Prove uniform acquisition/reopening resource bound for each admitted family, then test dense/expander-like, arbitrary directed and machine-generated negative controls. Dense residual fallback prevents false compression. Independent arbitrary midpoint tuples require depth*w bits if they must all be reopened, but this is not a lower bound on reachable active frames or on arbitrary algorithms.
P4: universal endpoint: deterministic ordinary-workspace decision within O(n), uniform for each fixed nondeterministic linear-space machine, all inputs. Equivalently seek O(log N) on arbitrary explicit directed graph for stronger L=NL route; do not infer converse. Explore representation-independent restart schedule, target-only certificates, recomputation, inductive counts and time-space tradeoffs. No assumption that paths, midpoint tuples, quotient width, or observations compress uniformly. If a specific scheme fails, keep exact obstruction separate from class separation.
P5: transfer only established resource bounds back into PNP, Paper9 and native LILA memory scheduling. Do not multiply unrelated performance improvements.

Acceptance: source-written and finite differential execution separated; user/local kernel check, then native bit-level measured implementation with checkpointed 90s bounded campaigns and explicit UNKNOWN, then original-machine endpoint proofs. No new Python semantics or CI. 

## Structured control update
The additional controls admit sparse frame encoding on larger finite index spaces, including an actual eight-cell binary tape. These are shallow positive paths, not representative worst-case search. The full baseline no longer performs ancestry rescans; packed modes pay reconstruction scans. Keep sparse delta as an adaptive mode, not a default universal compression claim. The dense 24-bit residual requires raw fallback. Complete configuration width and actual branch search depth must vary independently in the next scaling campaign.


## Second cut: continuation rather than stack compression
See [HyperfabricContinuationDeterminisation20261202.md](HyperfabricContinuationDeterminisation20261202.md). Original Chomsky/NFA/LBA/Kuroda endpoint retained. Branching quotient and weaker target-only ranked decision source implemented, streaming finite verification exercised. Acquisition and physical bit-space proof remain open.
