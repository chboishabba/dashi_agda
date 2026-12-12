# Macro peeling: recover long-height terminal geometry without stored rank — 2026-12-02

Entry cee1ff5a8a313200d19adbbfa609f49c8ebdc702, #1560. Controlling endpoint ordinary DSPACE(n)=NSPACE(n) for Chomsky context-sensitive languages. Classical finite reachability, policy replay, macro transitions, ranking and Savitch retain attribution. JMD/meta-introspector documented architecture separate from DASHI/Johl Brown direction. No claim of universal determinisation, halting decision or priority.

## Exact weld
HyperfabricMacroPeelingExact imports original ReachIn, appendReach, terminal and robust peeling. Macro edge F has an explicit expansion into an original finite path E. Expand concatenated macro path, retain original goal. Positive layer is sound by existing peeling plus expansion. Negative closure is independently checked on ALL literal original edges, not merely macro edges: otherwise a missed policy branch can yield false rejection. Admission yields original acceptance iff mark. Replay.run follows one partial policy using actual local edge evidence; failure is nothing, never original exclusion. Source written; no kernel run. Existing FinitePeeling stabilization applies to a finite macro relation with supplied edge decision; runtime instead scans bounded policies directly, full formal bounded policy enumeration and exact runtime correspondence remain open.

## Why this is needed
One-step peeling needs at least d+1 classes for a shortest accepting path d. Counter example from previous cut has exponential d but compact rank. Replace one-step witness with bounded original-path replay, not an oracle or uncharged macro jump. Use only original state, current replay state, bounded step counter (log N=O(n)), constant policy index and three K-bit vectors. For each original state try every constant slot policy for at most N-1 edges (minimum horizon one in single-state controls). Test every visited endpoint against previous positive mask. No memo, path stack, rank table or cached graph. Each productive round adds a class. The resulting conditional ordinary workspace bound is O(n+K+policy descriptor/evaluator scratch), including finite enumeration; time can be exponential (even quadratic in N per round). Source proof terms are not a physical space guarantee, typed arrays account only vector bytes. JS host heap/VM overhead and measured CPU time not claimed. Counter uses no supplied rank formula, only literal transitions and a control-state key. Policy set is deliberately incomplete: failure of all bounded constant choices is UNKNOWN. Cannot infer arbitrary bounded-space nondeterministic reachability from deterministic policy replay.

## Executed
Exhaustive 1–3 vertex graphs/all goals and all binary keys plus identity. Independent BFS for every admitted mark; compare one-step admission against bounded-policy macro admission. Counter widths 2/4/6/8: control key K=4, all configs verified locally, four seeds independently BFS checked per width; full original complement check. Policy obstruction requires two different slot choices in succession inside a single active class, so no constant policy solves it. The correct verdict remains UNKNOWN for that key and policy family. Exact Savitch fallback stays available conceptually; no integrated native dispatch yet.
```json
{
  "identity": 4164,
  "admitted": 20236,
  "refused": 16960,
  "graphChecks": 60428,
  "more": 0,
  "regressions": 0,
  "literalChecks": 10016,
  "counters": [
    {
      "n": 2,
      "N": 32,
      "oneStep": "negative-exit",
      "status": "CERTIFIED",
      "reason": "closed",
      "work": 1637,
      "rounds": 3,
      "growth": 2,
      "policyRuns": 96,
      "policyEdges": 1394,
      "maxReplay": 31,
      "K": 4,
      "horizon": 31,
      "vectorBytes": 3,
      "logicalRegisterAllowance": 65
    },
    {
      "n": 4,
      "N": 256,
      "oneStep": "negative-exit",
      "status": "CERTIFIED",
      "reason": "closed",
      "work": 87469,
      "rounds": 3,
      "growth": 2,
      "policyRuns": 768,
      "policyEdges": 85546,
      "maxReplay": 255,
      "K": 4,
      "horizon": 255,
      "vectorBytes": 3,
      "logicalRegisterAllowance": 83
    },
    {
      "n": 6,
      "N": 1536,
      "oneStep": "negative-exit",
      "status": "CERTIFIED",
      "reason": "closed",
      "work": 3048237,
      "rounds": 3,
      "growth": 2,
      "policyRuns": 4608,
      "policyEdges": 3036714,
      "maxReplay": 1535,
      "K": 4,
      "horizon": 1535,
      "vectorBytes": 3,
      "logicalRegisterAllowance": 95
    },
    {
      "n": 8,
      "N": 8192,
      "oneStep": "negative-exit",
      "status": "CERTIFIED",
      "reason": "closed",
      "work": 85845677,
      "rounds": 3,
      "growth": 2,
      "policyRuns": 24576,
      "policyEdges": 85784234,
      "maxReplay": 8191,
      "K": 4,
      "horizon": 8191,
      "vectorBytes": 3,
      "logicalRegisterAllowance": 113
    }
  ],
  "policyObstruction": {
    "status": "UNKNOWN",
    "reason": "negative-exit",
    "work": 62,
    "rounds": 2,
    "growth": 1,
    "policyRuns": 12,
    "policyEdges": 34,
    "maxReplay": 3,
    "K": 3,
    "horizon": 3,
    "vectorBytes": 3,
    "logicalRegisterAllowance": 44
  },
  "budgetRefusal": {
    "status": "UNKNOWN",
    "reason": "budget",
    "work": 1,
    "rounds": 1,
    "growth": 0,
    "policyRuns": 0,
    "policyEdges": 0,
    "maxReplay": 0,
    "K": 4,
    "horizon": 255,
    "vectorBytes": 3,
    "logicalRegisterAllowance": 83
  }
}
```

## Remaining endpoint
- Formal finite original configuration enumeration/cycle removal, occupied-mask proof, macro admission/scan correspondence, kernel verification. Reuse concurrent HyperfabricRepeatingMacroCertificateExact for periodic local replay, but do not conflate divergence certificate with branching accept.
- Seek compact state-dependent policy descriptors and symbolic ordered macro composition (Paper9, FRACDASH, PNP target-conditioned span). Charge failed probes, descriptor enumeration, replay, macro soundness and original negative closure. A policy with per-state choice table is exponential; a policy using actual reachability as oracle is circular. The hard theorem is uniform bounded-space acquisition or another direct evaluator.
- Counter obstruction separates one-step height from terminal complexity, not a complexity-class lower bound. Preserve explicit unknown and compare deterministic replay, rank certificate, one-step/macro peeling, coarse and general Savitch. Stop treating increasing feature count as universal proof. L=NL stronger sufficient route, not equivalent claim. No CI or new Python semantics.
