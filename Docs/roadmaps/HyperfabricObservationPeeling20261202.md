# Observation-relative peeling — Chomsky/Savitch/Kuroda continuation, 2026-12-02

Controlling endpoint: ordinary deterministic linear space for arbitrary fixed nondeterministic linear-bounded machines, not just stack compression. Keep classical REG/CF/CS/RE distinctions, NFA language equivalence and PDA separation. Paper9, PNP and LILA are donors, not replacement goals. Classical fixed-point/attractor algorithms, inductive invariants, abstract interpretation, Rabin–Scott, Savitch and Kuroda retain attribution; JMD/meta-introspector source architecture separate from DASHI and Johl Brown research direction. No external theorem admission or priority claim.

## Reaudit and weld
Parent 49e13950a5cbc9e2e9761016c2df76e0a5cd2baa; existing HyperfabricContinuationDecisionExact b049b67fe88dc38d6d353a35acda3982bce50e65 owns ranked terminal decision and branching quotient. Existing bounded midpoint source owns original ReachIn. #1548 72d8342f97edb0dc5dc8327f948c349b68a1f018 section57 blob 3edb708eff63771113418f7c9cbbfb8fbce65b4b (target-conditioned observation spans), section80 da9aeff6dfcba96dcec73d625987bc3583f08a7c (intrinsic residual census), section92 844a336daa69a082d1368c0d759a49b03d680059 (paid acquisition/terminal residual). These are donors for support selection, not proof that arbitrary nondeterministic tape observables close. No copied new independent observation ontology.

## Exact cut
For key q:S→K and goal G, define P0=empty and P(i+1)=Pi union {k: for every x with q(x)=k, G(x) or there exists original edge x→y with q(y) in Pi}. Each positive fibre is sound by induction on the layer. Once a layer has all goals positive and its complement is closed under ALL original edges, mark is exactly eventual reachability. Full branching congruence and full configuration histories are unnecessary. Stable peeling ALONE is insufficient; closure must be checked. Empty classes can be vacuously admitted by the formal operator; implementation retains only occupied classes (no fine state maps to empty). Exact correspondence of runtime occupied masks to formal predicates is a remaining refinement; no claim proof terms have bounded size. Terminal-only observation equality is weaker than uniform class descent: a goal and its non-goal predecessor in one class can block peeling even if both eventually accept.

HyperfabricObservationPeelingExact imports the original Terminal and ReachIn, supplies layerSound, negativePath, exact, collision. No universal key acquisition. Need kernel verification.

## Executed diagnostic
Finite graph identity and all binary observation maps; compare every admitted decision independently with forward BFS. Tape families: previous local scanned-bit obstruction, right-moving suffix OR, parity scan with finite parity control and a real nondeterministic dead branch. Literal unit head movement, no unbounded tape. Candidate key streams optional head and subset of scanned bit, suffix OR, suffix parity and whole parity, in increasing declared class count. No dense graph table or BFS in acquisition. For each candidate maintain positive/seen/blocked bitsets; temporary next and shifts/bit masks require O(K) additional scratch (not included in three-vector principal ledger). No per-class rank or history. Candidate search uses a constant feature mask and O(log n) indices; all candidate scans charged by capped work count (feature evaluation operations and host memory not measured). Rank-free layer acquisition has O(K) bit storage plus O(n) reusable scratch if observation/edge code is linear-space and K=O(n); this is a conditional model argument, not physical JS memory measurement. Reported registerBits is principal logical vectors and register allowance, not peak RSS or fully realized bit-machine proof. The three-vector representation may transiently hold more vectors; asymptotic remains O(K), constants not certified. Enumeration count N=4*n*2^n can be exponential; time not claimed polynomial. Width cap for tests permits K<=32*n. Failure controls include maximal-feature collision (leftward bit0 reader) and same verdict but no uniform rank level. No kernel/CI run.

```json
{
  "identityCases": 4164,
  "admittedCoarse": 16072,
  "refusedCoarse": 16960,
  "graphChecks": 60428,
  "tapeChecks": 927,
  "negativeControls": 5,
  "cases": [
    {
      "L": 2,
      "kind": "local",
      "N": 32,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 437,
      "rounds": 3,
      "adds": 2,
      "K": 8,
      "registerBits": 90,
      "trials": 2,
      "refusedKeys": 1,
      "largestRegisters": 103,
      "head": 0,
      "mask": 1,
      "positiveClasses": 4
    },
    {
      "L": 2,
      "kind": "suffix-or",
      "N": 32,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 1339,
      "rounds": 4,
      "adds": 3,
      "K": 16,
      "registerBits": 117,
      "trials": 7,
      "refusedKeys": 6,
      "largestRegisters": 130,
      "head": 0,
      "mask": 3,
      "positiveClasses": 7
    },
    {
      "L": 2,
      "kind": "suffix-parity",
      "N": 32,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 3105,
      "rounds": 4,
      "adds": 3,
      "K": 16,
      "registerBits": 117,
      "trials": 15,
      "refusedKeys": 14,
      "largestRegisters": 130,
      "head": 1,
      "mask": 4,
      "positiveClasses": 8
    },
    {
      "L": 4,
      "kind": "local",
      "N": 256,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 3461,
      "rounds": 3,
      "adds": 2,
      "K": 8,
      "registerBits": 108,
      "trials": 2,
      "refusedKeys": 1,
      "largestRegisters": 122,
      "head": 0,
      "mask": 1,
      "positiveClasses": 4
    },
    {
      "L": 4,
      "kind": "suffix-or",
      "N": 256,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 28315,
      "rounds": 6,
      "adds": 5,
      "K": 32,
      "registerBits": 186,
      "trials": 18,
      "refusedKeys": 17,
      "largestRegisters": 200,
      "head": 1,
      "mask": 2,
      "positiveClasses": 16
    },
    {
      "L": 4,
      "kind": "suffix-parity",
      "N": 256,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 32482,
      "rounds": 6,
      "adds": 5,
      "K": 32,
      "registerBits": 186,
      "trials": 19,
      "refusedKeys": 18,
      "largestRegisters": 200,
      "head": 1,
      "mask": 4,
      "positiveClasses": 16
    },
    {
      "L": 6,
      "kind": "local",
      "N": 1536,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 20741,
      "rounds": 3,
      "adds": 2,
      "K": 8,
      "registerBits": 120,
      "trials": 2,
      "refusedKeys": 1,
      "largestRegisters": 134,
      "head": 0,
      "mask": 1,
      "positiveClasses": 4
    },
    {
      "L": 6,
      "kind": "suffix-or",
      "N": 1536,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 175003,
      "rounds": 8,
      "adds": 7,
      "K": 48,
      "registerBits": 246,
      "trials": 18,
      "refusedKeys": 17,
      "largestRegisters": 260,
      "head": 1,
      "mask": 2,
      "positiveClasses": 24
    },
    {
      "L": 6,
      "kind": "suffix-parity",
      "N": 1536,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 210838,
      "rounds": 8,
      "adds": 7,
      "K": 48,
      "registerBits": 246,
      "trials": 19,
      "refusedKeys": 18,
      "largestRegisters": 260,
      "head": 1,
      "mask": 4,
      "positiveClasses": 24
    },
    {
      "L": 8,
      "kind": "local",
      "N": 8192,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 110597,
      "rounds": 3,
      "adds": 2,
      "K": 8,
      "registerBits": 138,
      "trials": 2,
      "refusedKeys": 1,
      "largestRegisters": 153,
      "head": 0,
      "mask": 1,
      "positiveClasses": 4
    },
    {
      "L": 8,
      "kind": "suffix-or",
      "N": 8192,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 1017569,
      "rounds": 10,
      "adds": 9,
      "K": 64,
      "registerBits": 315,
      "trials": 19,
      "refusedKeys": 18,
      "largestRegisters": 330,
      "head": 1,
      "mask": 2,
      "positiveClasses": 32
    },
    {
      "L": 8,
      "kind": "suffix-parity",
      "N": 8192,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 1252712,
      "rounds": 10,
      "adds": 9,
      "K": 64,
      "registerBits": 315,
      "trials": 20,
      "refusedKeys": 19,
      "largestRegisters": 330,
      "head": 1,
      "mask": 4,
      "positiveClasses": 32
    },
    {
      "L": 10,
      "kind": "local",
      "N": 40960,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 552965,
      "rounds": 3,
      "adds": 2,
      "K": 8,
      "registerBits": 150,
      "trials": 2,
      "refusedKeys": 1,
      "largestRegisters": 165,
      "head": 0,
      "mask": 1,
      "positiveClasses": 4
    },
    {
      "L": 10,
      "kind": "suffix-or",
      "N": 40960,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 5239393,
      "rounds": 12,
      "adds": 11,
      "K": 80,
      "registerBits": 375,
      "trials": 19,
      "refusedKeys": 18,
      "largestRegisters": 390,
      "head": 1,
      "mask": 2,
      "positiveClasses": 40
    },
    {
      "L": 10,
      "kind": "suffix-parity",
      "N": 40960,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 6665512,
      "rounds": 12,
      "adds": 11,
      "K": 80,
      "registerBits": 375,
      "trials": 20,
      "refusedKeys": 19,
      "largestRegisters": 390,
      "head": 1,
      "mask": 4,
      "positiveClasses": 40
    }
  ],
  "familyRefusal": {
    "status": "UNKNOWN",
    "reason": "family-exhausted",
    "work": 47376,
    "trials": 32,
    "refusedKeys": 32,
    "largestRegisters": 881
  },
  "budgetRefusal": {
    "status": "UNKNOWN",
    "reason": "budget",
    "work": 1,
    "trials": 1,
    "refusedKeys": 0,
    "largestRegisters": 107
  },
  "refinementChecks": 544,
  "refinements": [
    {
      "L": 4,
      "kind": "left-bit",
      "N": 256,
      "baseTrials": 32,
      "baseWork": 47376,
      "combinedWork": 51344,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 3968,
      "rounds": 6,
      "adds": 5,
      "K": 32,
      "registerBits": 186,
      "trials": 1,
      "maxRegisters": 209,
      "descriptorBits": 23,
      "mask": 0,
      "row": 1,
      "support": 1
    },
    {
      "L": 4,
      "kind": "left-pair",
      "N": 256,
      "baseTrials": 32,
      "baseWork": 52221,
      "combinedWork": 97222,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 45001,
      "rounds": 6,
      "adds": 5,
      "K": 64,
      "registerBits": 285,
      "trials": 27,
      "maxRegisters": 308,
      "descriptorBits": 23,
      "mask": 1,
      "row": 3,
      "support": 2
    },
    {
      "L": 6,
      "kind": "left-bit",
      "N": 1536,
      "baseTrials": 32,
      "baseWork": 285024,
      "combinedWork": 315744,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 30720,
      "rounds": 8,
      "adds": 7,
      "K": 48,
      "registerBits": 246,
      "trials": 1,
      "maxRegisters": 269,
      "descriptorBits": 23,
      "mask": 0,
      "row": 1,
      "support": 1
    },
    {
      "L": 6,
      "kind": "left-pair",
      "N": 1536,
      "baseTrials": 32,
      "baseWork": 314701,
      "combinedWork": 752289,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 437588,
      "rounds": 8,
      "adds": 7,
      "K": 96,
      "registerBits": 393,
      "trials": 46,
      "maxRegisters": 416,
      "descriptorBits": 23,
      "mask": 1,
      "row": 3,
      "support": 2
    },
    {
      "L": 8,
      "kind": "left-bit",
      "N": 8192,
      "baseTrials": 32,
      "baseWork": 1523616,
      "combinedWork": 1724320,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 200704,
      "rounds": 10,
      "adds": 9,
      "K": 64,
      "registerBits": 315,
      "trials": 1,
      "maxRegisters": 341,
      "descriptorBits": 26,
      "mask": 0,
      "row": 1,
      "support": 1
    },
    {
      "L": 8,
      "kind": "left-pair",
      "N": 8192,
      "baseTrials": 32,
      "baseWork": 1683341,
      "combinedWork": 5075920,
      "status": "CERTIFIED",
      "reason": "closed-complement",
      "work": 3392579,
      "rounds": 10,
      "adds": 9,
      "K": 128,
      "registerBits": 510,
      "trials": 69,
      "maxRegisters": 536,
      "descriptorBits": 26,
      "mask": 1,
      "row": 3,
      "support": 2
    }
  ],
  "refinementBudgetRefusal": {
    "status": "UNKNOWN",
    "reason": "budget",
    "work": 1,
    "trials": 1,
    "maxRegisters": 209
  }
}
```

## Remaining reverse-solve
1. Finish original finite tape enumeration/cycle-removal proof and kernel checks (prior owners still pending). No need to rebuild NFA, literal tape or midpoint.
2. Formal Fin-indexed bitset iteration, occupied class proof and finite strict-growth bound (<=K productive rounds), literal edge scan soundness/completeness. Realize native bit-machine model with reusable buffers and count candidate/discovery/decoder memory. Do not claim a space bound from JS object counts.
3. Close uniform family theorem for literal local, suffix OR, parity (explicit O(n) class keys and local proof). Adaptive feature refinement: when closure fails, preserve concrete obstruction; derive original reachable/missing distinctions with independently checked path/region or known controls. Extend sparse normal/ANF or signed coordinate basis from #1548 without materializing exponential feature support. Maximal feature collision demonstrates necessity of a new observation, not a class separation. A same-verdict class may require rank stratification rather than an extra acceptance bit.
4. Universal target: either compact observation classes with uniform acquisition and O(n) workspace, compact rank evaluator from previous cut, or alternative direct deterministic evaluator. No assumption every LBA admits K=O(n) classes; no inference from finite tests. Keep exact Savitch fallback, UNKNOWN on bounded search, distinct witness/readout costs. Deterministic complement/inductive counting is a separate prior-art comparison. Transfer only established results to PNP/Paper9/LILA.

## Sparse-normal refinement follow-through
Reused the #1548 sparse normal support pattern: add one GF(2) row to the existing observation, evaluated as parity of the selected tape cells. The candidate generator enumerates one- and two-coordinate supports and optional existing feature masks with head stratification, explicitly charging every failed candidate. No oracle-derived rank or mark and no stored search list. Base feature family refuses the left-bit and left-pair controls; refined family succeeds at L=4,6,8. Left-pair uses actual local left moves, at head1 XOR the scanned bit into finite control, at head0 accept iff control XOR scanned bit is one. Dead branch remains enabled. Refinement tests independent forward reference on original configurations. The first-stage failure remains a receipt, not an undecidability claim. Formal Refinement.liftLayer proves monotonic positive-layer transport under a genuine key factorization; negative closure must still be independently checked. This is a bounded support search, not the full PNP ANF compiler; arbitrary nonlinear or dense observation discovery is not established. The extra support descriptor and reusable register allowance are charged; feature bit evaluation, transient vectors and native allocation remain separate, so reported logical model is not physical memory. Formula families have a uniform O(L) declared class bound; no general LBA completeness theorem. Preserve exact Savitch fallback and explicit refusal.


## Finite-height cut
See [HyperfabricFinitePeelingHeight20261202.md](HyperfabricFinitePeelingHeight20261202.md). The finite rank process is instantiated, and an exponential-distance counter separates one-step peeling from compact terminal rank. No universal class-count assumption.


## Fourth cut: readiness-conflict-driven local refinement

Parent 1ba6645df6876c11cd7c57a63bc82884d8f52d4e; actual prior source 5c4fe93c1c144b0296fa53bfb884838eda373c82; existing HyperfabricObservationPeelingExact 9776b07acb756774e30558d2826f31386d4f388c owns liftLayer/liftSound. Classical CEGAR/partition refinement and inductive attractors, DASHI integration, JMD architecture separately attributed. Reuse original tape and independent BFS via opt-in API; default campaign unchanged.

At a stalled positive set P, scan original negative states for x with Goal(x) or an original edge into P. If none, all goals marked and complement closed: exact. If one exists, some y in its same class is blocked, else class would enter next layer. This is an exact readiness collision, not proof of distinct eventual verdicts. Acquire a Boolean discriminator from actual feature family; if none UNKNOWN. Local split retains parent ID for f=0, creates child for f=1; parent was negative so old positive mask unchanged. Global split doubles declared classes and duplicates old marks. Retained positive states stay sound by refinement projection; new positive classes enter through original all-members progress. Finite identity-separating family must terminate when all occupied fibres singleton, subject to budget. New Agda source proves blocked progress, necessity of readiness separation, feature separation; mixed-layer bitset transport and concrete kernel remain unpaid.

Compare first local discriminator, scored local (four streaming counts, immediate admissible population), global first discriminator. Actual tape bit and two-bit normal features and prior scanned/suffix/whole observations; no BFS used for acquisition. Logical work charges scans, readiness/edge tests, feature calls, rule scans, proposed features and global lift; actual feature evaluation bit work and JS heap not measured. Four principal K-bit vectors, descriptor and register allowance not physical peak; local rules cost O(K log(n+K)), so K=O(n) alone insufficient. Explicit descriptor cap 128L and class cap 32L in tape controls, work cap 5M per arm. Refusals are not rejection. Independent BFS checks all small and selected larger original states. No CI, Python semantics, native/GPU or kernel acceptance.

Receipt scripts/receipts/hyperfabric_peeling_stall_20261202.json: 4164 graph cases, 12420 graph readouts, 2104 tape readouts, 4 negative controls. Detailed per-mode cost and refusals retained. Next P0: compact shared descriptors or source-derived feature selection, family-specific all-width proofs, actual bit-machine accounting and original bounded tape enumeration/cycle removal. Universal Kuroda remains open.
