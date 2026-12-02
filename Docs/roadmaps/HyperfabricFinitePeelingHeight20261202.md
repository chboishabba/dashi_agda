# Finite peeling, rank height and the actual determinisation endpoint — 2026-12-02

Entry 1ba6645df6876c11cd7c57a63bc82884d8f52d4e, PR #1560. Origin remains Chomsky hierarchy, NFA determinisation, deterministic/nondeterministic LBA (Kuroda), Savitch. PNP, Paper9, native learning are donors only. Classical subset construction, fixed points, ranking and space simulation retain attribution; JMD/meta-introspector original architecture, DASHI source and Johl Brown research direction separate. No new priority or external theorem authority.

## Actual recovered owners
- HyperfabricObservationPeelingExact 9776b07acb756774e30558d2826f31386d4f388c: fibre layer and refinement.
- FiniteRankedRefinementStabilizationExact 397577356a430d3f355301d4039c8e8c83e98cd4: stabilization by strict rank, directly reused, not re-proved.
- HyperfabricBoundedMidpointReachabilityExact 4bec1559eb4a24f044ecf6ccdebe89587a6d95ec: finite enumeration membership and existential scan, reused.
- HyperfabricContinuationDecisionExact b049b67fe88dc38d6d353a35acda3982bce50e65: original path rank/exclusion theorem.
- Concurrent HyperfabricRepeatingMacroCertificateExact 3184c94cb523d83dc0068d06f596d86a3793f87f: deterministic recurrence certificate, not branching finite decision. Preserve PNF export.

## Formal construction
Finite Bool Vec over Fin K, exact tabulation, equality decision, popcount monotonicity and strict growth when an inclusive mask changes. Instantiate existing RankedRefinementProcess with bound K. Finite original-state list membership and decidable edge/goal are explicit premises; no false claim that materializing that list is affordable. Compute each class's universal progress by original source scan and reuse existential successor scan. Exact Boolean update to source Layer, exact iteration, stable code within K and admission with independent goal/complement closure. Vacuous empty fibres admitted in proof, runtime occupied classes only; on occupied classes equivalent by induction because progress refers only to actual source/target states. Need formal occupied-mask weld and native iterator rather than evaluating the proof-producing list algorithm. No Agda kernel run.

Height.layerBound proves every admitted configuration in layer n has a literal accepting path of length < n. Combined with finite stabilization, success requires shortest accepting path < K (up to empty-layer indexing: stable depth ≤ K). Thus any successful synchronous one-step robust peeling key requires at least d+1 classes for an accepted seed of shortest distance d. This is a bound on THIS evaluator, not all observation systems or all deterministic algorithms. Sufficient.rankedLayer supplies the reverse construction: a positive class mark with natural class rank bounded by H and one descending original successor per positive non-goal yields layer H+1; independent negative closure then pays exact admission. A class-level rank must factor through the key; a fine configuration rank need not.

## Uniform workspace theorem (algorithmic, conditional)
Given fixed nondeterministic LBA and input length n, enumerate each original configuration with O(n)-bit bounded mixed-radix counter; compute finite outgoing edges with O(n) reusable scratch. For a uniform key into K≤c*n classes whose evaluator and descriptor discovery require O(n) space, use exactly three packed K-bit vectors (previous positive, seen, blocked), update each byte in place only AFTER complete original scan. At most K productive rounds, plus one stable scan and one independent negative closure scan. Work can be exponential; space O(n+K). No rank table, no original-state table, no arbitrary-size work counter: finite loop counters use O(n+log K) bits, optional diagnostic counters excluded. Enumeration input, keys, adjacency, scratch and discovery charged. The native bit-TM realization and formal original Fin/Vec enumerator/cycle removal remain pending. This is not a universal claim that such keys exist. The formal Vec source is proof-producing, not a claim of erased evaluation space. Existing five structured scan families admit class rank O(n): include head index, control, sufficient bit/OR/parity (left-pair also scanned bit) and distance-to-end; positive non-goal productive edge moves toward terminal or accepts. The local machine instead needs one step. This family argument requires literal case-split proof to be kernel checked; runtime tests are not that proof.

## Stronger negative control: literal binary counter
Four controls: carry, reset, accept, dead; fixed binary tape and unit head motion. Carry clears a scanned 1 and moves right, overflowing at right end accepts; scanned 0 sets it and switches to reset; reset moves left then resumes carry. Each nonterminal also has an enabled branch into the absorbing dead control. Starting at all zeros, the sole productive branch completes 2^n-1 increments before overflow. Every successful path follows it, so shortest distance ≥2^n. For arbitrary configuration with head h, tape integer t, let v in carry be ((t>>h)<<h)|(2^h-1), in reset v=t. Rank=(2^n-1-v)*(2n+2)+phase, phase=n-h in carry or n+h+1 in reset; terminal rank zero. On carry-1 move v stays constant and phase drops; on carry-0 v strictly increases and compensates for phase reset; reset left drops phase, reset-to-carry drops phase at same v, overflow reaches goal. Mark all except dead. Thus an O(n)-bit rank evaluator has a simple uniform local proof for all configurations, yet ANY successful one-step peeling needs exponentially many classes for zero seed. This sharply separates the two routes; do not keep expanding the key to force peeling. Neither this counter nor its rank solves arbitrary LBA. No claim that an independently discovered counter rank has been acquired: formula is constructed explicitly, not search output. A deterministic counter is already easy; nondeterministic dead edges make a branching control, not an NL-hard source.

## Executed V8 receipt
Packed Uint8Array vectors with bytewise in-place post-scan merge; exact small directed graph reference and independently built predicate-layer check. Identity and every binary map up to 3 vertices/all goals. Counter widths 2,4,6,8,10,12; verify rank on ALL configurations and enabled edges; stream unique productive branch and compare increment count. Report actual typed-array byte count only, separate logical rank register allowance; JS host heap and interpreter not measured. No CI/kernel or native proof.
```json
{
  "identity": 4164,
  "coarse": 16072,
  "refused": 16960,
  "comparisons": 60428,
  "packedAgreement": 37196,
  "rankEdges": 371376,
  "counters": [
    {
      "n": 2,
      "N": 32,
      "shortestDistance": 10,
      "requiredPeelingClasses": 11,
      "linearKeyClasses": 8,
      "rankBits": 5,
      "rankRegisterAllowance": 34,
      "rankEdges": 48,
      "packedRefusal": "negative-exit",
      "packedBytes": 3
    },
    {
      "n": 4,
      "N": 256,
      "shortestDistance": 56,
      "requiredPeelingClasses": 57,
      "linearKeyClasses": 16,
      "rankBits": 8,
      "rankRegisterAllowance": 46,
      "rankEdges": 384,
      "packedRefusal": "negative-exit",
      "packedBytes": 6
    },
    {
      "n": 6,
      "N": 1536,
      "shortestDistance": 246,
      "requiredPeelingClasses": 247,
      "linearKeyClasses": 24,
      "rankBits": 10,
      "rankRegisterAllowance": 54,
      "rankEdges": 2304,
      "packedRefusal": "negative-exit",
      "packedBytes": 9
    },
    {
      "n": 8,
      "N": 8192,
      "shortestDistance": 1012,
      "requiredPeelingClasses": 1013,
      "linearKeyClasses": 32,
      "rankBits": 13,
      "rankRegisterAllowance": 66,
      "rankEdges": 12288,
      "packedRefusal": "negative-exit",
      "packedBytes": 12
    },
    {
      "n": 10,
      "N": 40960,
      "shortestDistance": 4082,
      "requiredPeelingClasses": 4083,
      "linearKeyClasses": 40,
      "rankBits": 15,
      "rankRegisterAllowance": 74,
      "rankEdges": 61440,
      "packedRefusal": "negative-exit",
      "packedBytes": 15
    },
    {
      "n": 12,
      "N": 196608,
      "shortestDistance": 16368,
      "requiredPeelingClasses": 16369,
      "linearKeyClasses": 48,
      "rankBits": 17,
      "rankRegisterAllowance": 82,
      "rankEdges": 294912,
      "packedRefusal": "negative-exit",
      "packedBytes": 18
    }
  ]
}
```

## Reverse solve
1. Kernel check finite source (including actual Fin/Vec enumeration, occupied mask, admission scanner, simple path bound). Supply literal counter local proof in Agda and uniform scan family proofs; no new mandatory representation.
2. Portfolio: use ranked terminal admission for long-height/small description, rank-free peeling for bounded class height, exact coarse Savitch for sublinear key, ordinary Savitch fallback. Uniform acquisition remains the controlling open theorem. Don't confuse exponential shortest paths with superlinear necessary workspace.
3. Recover existing PNP target observation/ANF and signed residual owners for general source-derived rank construction and adaptive contraction, not a catalogue of more handpicked features. Seek macro-edge rank descent with original local path replay and paid acquisition; compare concurrent macro certificate, Paper9 ordered products. For unrestricted LBA, no free shortcut certificate or witness search. Prove resource bound and explicit obstruction, not another benchmark-only cut.
4. Keep regular, pushdown and LBA language authority distinct. Universal DSPACE(n)=NSPACE(n) remains open here. L=NL stronger sufficient route; no converse inferred. Transfer only proven gains.


## Macro-height weld
See [HyperfabricMacroPeeling20261202.md](HyperfabricMacroPeeling20261202.md): bounded original policy replay admits counter with four classes and no rank table. Policy acquisition and original negative closure are separate; incomplete policy family stays UNKNOWN.
