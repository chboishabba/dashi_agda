# Hyperfabric universal computation and infinite enclosure — 2026-12-01

## Objective and authority

Coarse solve: a single time-indexed typed hyperfabric encloses the complete execution object, including arbitrarily long and genuinely nonterminating trajectories. A stopped trajectory has a distinct absorbed marker. Fine solve: factor a universal instruction set into local stalk restrictions, prove selection and assembly correct in both directions, glue the resulting state transitions, and expose every finite observation without a halting oracle.

This is a new, master-based focused PR, not a rewrite of #1291 or #1548. Base c67d5d0e51f98d6171e77f440ddacc717a3201d8. All source below is **written, not Agda kernel-accepted**. Finite exact BigInt mirrors have been executed independently; these are not kernel receipts or native runtime tests. No CI invocation, no ESD edits, no Python semantics.

## Reuse / prior art / actual source audit

| Owner | Reuse and boundary |
| --- | --- |
| DASHI.Reasoning.TypedHyperfabricCore | Actual TypedHyperfabric, GlobalSection, incidence, restriction, compatibility and trace; imported directly. |
| DASHI.Reasoning.LocalFibreHyperfabricExact and #1291 c68b44f37c89b54d9ba0b5ef18ab4753c7dd5f04 | Typed local-fibre and pants interface/compatibility machinery; no inference from topology alone to dynamics. |
| DASHI.Foundations.StratifiedResolutionTowerExact | Actual ResolutionTower and InverseLimitPoint, instantiated with checked execution prefixes. |
| DASHI.Analysis.CollatzSyracuseResidualInverseLimitObstructionExact | All-horizon survival / inverse-limit obstruction pattern; re-specialized to exact machine trajectories. |
| DASHI.Moonshine.OggSSPSignedRadixInverseLimitExact | Existing compatible signed radix history; not equated to time/history or analytic p-adic field by definition. |
| DASHI.ComputerScience.TinyRadixNeutralRegisterMachineExact | Actual executable Nat-register ISA; imported separately, with explicit halt flag. |
| DASHI.Interop.VerifiedFractranCrankPipeline | General guarded exponent-vector transport and BIDI compiler interfaces; relevant next weld, not presumed inhabited for all machines. |
| DASHI.Combinatorics.FractranCOL | Three-rule terminating EV5 toy; negative control, not universal FRACTRAN. |
| DASHI.Programmes.FRACDASHNumericInterpreterTargetExact | Ordered first-applicable semantics; use for actual integer/prime guard weld. |
| DASHI.Combinatorics.TriadFiveFractranIndex | Triadic bank/coordinate donor, not an arbitrary-program interpreter. |
| #1548 aef8453b2507c60164756a3b8e82a72f9af6276c, section 65 actual tape hyperfabric | Source-owned replay/consumer/quotient and costs. Computational simulation does not itself give a polynomial resource bound or P vs NP result. |
| DASHI.ComputerScience.UniversalComputabilityExternalResultExact | Model-specific halting theorem contract; external theorem import is a separate acceptance gate. |

Audit was targeted: actual relevant master sources, #1291 and #1548 metadata/changed inventories and section 65; #1291 has a large/truncated changed-file inventory and no exhaustive audit of every branch is claimed. Other candidate donors must be checked before duplicating them.

Classical attribution: Minsky, Computation: Finite and Infinite Machines (1967); Dudenhefner, Certified Decision Procedures for Two-Counter Machines, FSCD 2022, Definition 2 and Theorem 6, DOI 10.4230/LIPIcs.FSCD.2022.16. The CM2 instruction set has increment/fallthrough and positive decrement/jump, zero/fallthrough; not all two-counter ISAs are universal. Conway FRACTRAN (1987) is a distinct donor. Typed hyperfabric source calibration Duta et al., arXiv:2309.17116; resolution tower calibration Mac Lane and Goresky/MacPherson as retained by original owners. Keep original JMD and DASHI source ownership distinct; no new priority claim on classical universality.

## Constructed whole cut

1. HyperfabricUniversalHistoryExact: History fabric indexed by Nat; before restriction is step, after restriction is identity. GlobalSection compatibility yields sectionStep. Conversely orbit generates section. sectionDetermined proves pointwise uniqueness from the initial stalk. CheckedPrefix retains all states and transition evidence; prefixTower drops only the last extension. enclose and reopen are BIDI at every vertex and at the entire raw prefix (not proof/receipt identity).
2. Partial: Maybe state distinguishes active from absorbed stop. whole exists for every seed without deciding termination. Diverges is productive all-horizon liveness; Halts is a finite stopped witness. divergenceExcludesHalt and noHaltImpliesDivergence are constructive because each step result is decidable. LiveEnclosure iff Diverges at every observation. A stopped marker is not an active transition.
3. Config/Instruction/LocalEdge: exact finite programs with two unbounded Nat counter stalks and explicit control. compileEdges and chooseEdge; compileCorrect for every instruction and configuration. Simulation proves allTimeCorrect, both halting directions, both divergence directions, and wholeNativeAgrees. Growth and Loop have inductive all-horizon proofs; stop and zero/positive guards have literal checks.
4. HyperfabricGuardedStalkComputationExact: control/A/B vertex roles; actual local laneEffect maps to Maybe Nat. assembleMaybe fails closed on any blocked guard. factor proves agreement with guarded reference edge. sectionFromEdge and sectionSound are BIDI on HF.GlobalSection, sourceRoundtrip and targetRoundtrip recover both endpoints. spatialDispatch uses lane assembly, not source reference execution. SpatialHistory proves all-time, halt/divergence and whole-history transport. Both growth and loop obtain spatially realized live inverse points.
5. HyperfabricCM2UniversalityAdapterExact: concrete CM2 instruction grammar, offset-aware compiler, fetchCorrect, independent CM2 execute, geometryCorrect, WholeSimulation.allTime and both halt/divergence directions. This is an explicit simulation of the published universal instruction set (classical universality theorem still external to this Agda proof). No claim that every hyperfabric topology is universal.
6. DASHI.Unified.PNFHyperfabric exports the concrete growth inverse point, live enclosure and spatial CM2 simulation theorem. Existing Unified.Everything imports PNFHyperfabric.

## Executed bounded differential tests

scripts/check_hyperfabric_universal_history_20261201.js. Executed equivalent BigInt test bodies in local JS execution environment:
- 784 two-instruction guarded programs, 150528 configurations, 53760 no-step configurations.
- 124965 local lane assembly/edge parity checks (includes histories and large-counter cases).
- 20162 history steps, 227 bounded prefix projection/endpoint checks; growth and loop each 10000 steps; transfer and stop reach absorbed marker.
- Two large/zero counter guards including 3^256. This is exact BigInt, not a native ternary-carry implementation.
- 1000 three-instruction CM2 programs, 100000 independent source/compiled comparisons, 25000 no-step configurations.

Finite test evidence applies to the mirrors only. Infinite growth and loop are source-written induction proofs; no finite test is used to assert divergence. Earlier conversational prototype counts are not the controlling executable receipt.

## Exact remaining obligations / sequence

| Gate | Source state | Acceptance / exact remaining weld |
| --- | --- | --- |
| U0 Published universal ISA | CM2 grammar and compiler written | Check source model against Definition 2, external universality/halting theorem and input/output convention; explicit source theorem inhabitant in UniversalComputabilityExternalResultExact or checked external theorem adapter. |
| U1 Spatial computation | Local Nat-stalk BIDI written | Kernel-check factor, sectionFromEdge, sectionSound; prove selected edge identity / first-enabled trace and retain blocked prefix and address, not just result. |
| U2 Time/history | CheckedPrefix inverse tower and global section BIDI written | Kernel-check enclose, reopen, encloseReopenPrefix; add canonical edge/rule trace history and observation projection for arbitrary consumer. |
| U3 Partial computation | LiveEnclosure and divergence/halt BIDI written | Kernel-check constructive proof; retain active/absorbed distinction and finite witness vs all-horizon evidence. |
| U4 Universal simulation | geometryCorrect and WholeSimulation written | Kernel acceptance of CM2 compiler and all-time BIDI; fixed universal program with concrete input/output encoding as an additional acceptance case, not a substitute for arbitrary-program theorem. |
| U5 Native signed/369 execution | Nat stalk semantics, not yet signed digit runtime | Reuse signed radix/SSP owners; construct canonical finite-support signed digit encoding, decode/encode, carry and borrow/zero branch commuting with laneEffect; prove guard equivalence and no wrap or overflow; growth across arbitrarily many levels. Preserve 369 address and residual identity, not fixed-depth projection. |
| U6 FRACTRAN / FRACDASH | Prior generic owners located | Uniform prime-control compiler with fresh intermediate control for cancellations/self-jumps; first-enabled selection and divisibility equivalence, decode-back and exact trace; signed exponent proof and arbitrary-length program. Do not substitute terminating FractranCOL. |
| U7 Cost / execution | Exact mirror checks only | Native Agda kernel first, then existing Rust runtime / SLR consumer integration if required; exact memory/bit cost, allocation, transition scheduler, and finite-prefix throughput. No polynomial speed claim. |
| U8 TOE / cross-domain | PNF import and concrete inhabitants written | Verify exact-head import path; then cross-pollinate #1291 and #1548 with proof ownership and no P vs NP promotion. |

## Acceptance

Run the focused kernel targets individually with the repository-pinned Agda and stdlib settings (or existing local referee):
- DASHI/ComputerScience/HyperfabricUniversalHistoryExact.agda
- DASHI/ComputerScience/HyperfabricGuardedStalkComputationExact.agda
- DASHI/ComputerScience/HyperfabricCM2UniversalityAdapterExact.agda
- DASHI/Unified/PNFHyperfabric.agda

Run: node scripts/check_hyperfabric_universal_history_20261201.js

Record exact HEAD, toolchain versions, elapsed time and explicit kernel acceptance separately from executed JS mirror. No GitHub CI requested. No finite machine or finite observation promoted to a universal halting decider. A whole computably presented history does not require infinitely many physical records and does not promise that an arbitrary predicate on the whole history is decidable.
