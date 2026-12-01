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

## 2026-12-01 — network decidability / Collatz / Section 82 cross-pollination

Research direction (Johl Brown, discussion 2026-12-01): decidability as a consumer of the entire indexed hyperfabric, not as sequential simulation alone. Classical reachability, induction, semidecision and undecidability are prior art (Turing 1936; Minsky 1967; Dudenhefner 2022 for the specific CM2 model); DASHI owns the typed integration, not those classical results. JMD/meta-introspector attribution remains exactly as in DistributedEpistemicFabricSourceAtlasExact.attributionRule, including Brown's discussion-origin proposals, observed JMD implementation architecture and separate DASHI reconstruction. No licence or proof authority inferred from attribution.

### Recovered actual owners

- Master CollatzSyracuseResidualInverseLimitObstructionExact blob 4f8a75cafb9533819ed47b3b7adb3bae31ff6013: same-start all-horizon survival and inverse point, strict-descent incompatibility.
- Master CollatzSyracuseUniversalStoppingCompilerExact blob cc56ed087a9a3855b846362a9d0ebcc124aefb39: literal strict-descent producer iff universal stopping.
- Master CollatzSyracuseTOEMaxCutExact blob 6b8bb7796df10de9fd7dfa5e9cf19454d1194708: C13d all-start producer, finite barrier and unbounded residual remain open in the inspected owner. Source-written status only; no blanket claim about other branches.
- HistoryTimeIndexedConsumerFibreExact blob a0c588a4f110e4fc973a6010c52a04fbfb5340d1: freeze consumer/version during producer refinement; reaudit consumer revision.
- #1548 Section82 d57582fb348714afda693d4401c1855df6715d3b roadmap blob 64d6bf2149ca605d7ddba5477c9d477e7b455456: actual source-indexed moment lattice, empty intersection with retained multiplicity, signed spectral cancellation, ANF terminal observer; no universal resource or support bound. GovernedIndexedResidualCubeExact blob 42b70ebb7376813076934f2245ce6011b76f10c8 and RecursiveHyperfabricQuotientExact blob 0b8cd110d5c64cb1c47a7d9c8f20e2d1bc89834c read back at that ref. Consumer closure is not a free computable quotient or uncharged clock.
- UniversalComputabilityExternalResultExact: exact model-relative halting decider/undecidability contract, reused directly.
- DistributedEpistemicFabricSourceAtlasExact blob 81015b036fd93dfd3018eb3b3a2aa38f72a4d59f: attribution alias reused.

### Constructed network observer cut

New owner DASHI/ComputerScience/HyperfabricNetworkDecidabilityExact.agda:

1. Network.Reaches / Avoids are predicates on the actual inverse point produced by History.enclose. They are existential finite target hit vs all-horizon exclusion. avoidsExcludesReach and noReachToAvoids are constructive.
2. ClosedRegion supplies initial membership, transition closure and disjointness from target; regionExcludesTarget constructs all-horizon exclusion, so nonhalting can be certified without traversing an infinite trajectory.
3. NoHitThrough and prefixCheck retain cumulative checked finite negative evidence. observeThrough produces reached or unresolved; excluded requires an independent all-horizon witness. This three-way readout is an epistemic result, not an assertion of balanced-ternary digit implementation or total Boolean decision.
4. Collatz.networkLiteral proves pointwise agreement with the already-owned literal Syracuse iterate. Reach-one, strict-descent and survivor inverse-point adapters operate BIDI on exactly that source; allNetworkDescentToStopping reuses the existing well-founded compiler. The raw map continues after reaching one, cycling 1 -> 2 -> 1, so the declared target observer must not confuse recurrence with halting.
5. sourceModel and networkModel use the actual CM2 source and compiled infinite-history target. sourceToNetwork / networkToSource preserve the finite halt witness at the same time. pullbackDecider and networkUndecidability transport the existing model-relative undecidability contract; the external source theorem remains an explicit premise, not a postulate in this module.

### Next whole weld

- Embed proof-bearing readouts at the existing history/time/depth/iteration/version index, keeping history identity and rule paths even when endpoints merge. Reuse exact existing consumer closure/quotient owners; a Boolean terminal readout is not given for arbitrary histories.
- Generalize closed regions to certified rank/barrier and recurrent components, including signed residual cancellation and zero/nonzero distinction. Finite quotient reachability requires target preservation and complete sound successor semantics on the reachable quotient, not merely repeated keys or finite observed SCCs. A quotient that decides arbitrary halting cannot itself be uniformly effectively acquired.
- For Collatz: project actual parity cylinder/affine and strict-descent certificates onto the same original start; prove a finite target-hit producer for every x>1 to close C13d, or exhibit a same-start all-horizon survivor. An abstract residue survivor may fail to reopen to an integer trajectory; density and empty finite searches do not suffice. Use existing finite survivor barrier extraction rather than reconstruct it.
- Section82 style compression: preserve positive and negative channels, zero modes, path multiplicities and replay recipes; separate finite observer compression from global proof acquisition and resource bounds. An unresolved observation is not a zero coefficient or a divergent run.
- Kernel-check the new owner and earlier U0-U8 modules; source-written only here, no new runtime or kernel receipt. No CI invocation, ESD changes or Clay promotion.

## 2026-12-01 — N6/N7 indexed quotient and finite certificate acquisition

Research direction: Johl Brown, whole-history network decidability and balanced-ternary residual-preserving contraction. Existing DASHI theorem owners and classical finite-state reachability, deterministic future-equivalence and inductive invariants retain their attribution. JMD/meta-introspector source architecture retains the exact attribution in DistributedEpistemicFabricSourceAtlasExact; no source authority transfer. Section82 donor geometry is a readout, not the underlying fabric. No ESD or unrelated branch edits.

### Re-audit (actual source at #1560 entry 8ef965c8227d)

- CoarseFineRelativeFibreExact e5e7a1fe3e7375fbbd86ff4520ea2b34d4dd53d9: coarse/relative-fine exact reopening, one-step dynamic closure, target factorization, actual existing reduction constructor.
- ConsumerRelativeReductionKernelExact: existing consumerFuturePreserved and ExactResidualReopening; reused directly rather than new quotient type.
- CoarseDynamicsTraceCongruenceExact f76d42c9d94753c42fbcf6ae4a58cd0cb27595bf: existing dependent action trace safety; current deterministic one-action network specializes the same pattern.
- ConsumerIndexedUntanglingTowerExact d0a74c8dad9816b6171497e1e22f1e378c82703a: lossless heterogeneous residual tower, consumer terminal != exact terminal.
- GenericFuturePartitionRefinementExact cd2ff30ee1949d31fdba0c2f9543d9065d57e70c: finite-depth observation equivalence, stability propagation.
- FiniteRankedRefinementStabilizationExact 397577356a430d3f355301d4039c8e8c83e98cd4: bounded strict rank produces a stable code; requires actual rank inhabitant.
- HistoryTimeIndexedConsumerFibreExact a0c588a4f110e4fc973a6010c52a04fbfb5340d1 and GovernedIndexedResidualCubeExact: actual indexed closure and independent coordinate axes.
- CollatzSyracuseConstructiveSurvivorExtractionExact e28177cd6b6b30d83d6c55f6fd57c6af28c586c6: finite barrier extraction, inverse-survivor absence gives double negation only, explicit Nat-search Markov socket. CollatzSyracuseTerminalParityMaxCutExact 5d0205561cb8fa546f77e20cd16c5dc8bd06ac9d: all-start barrier producer and unbounded residual remain explicitly open. CollatzSyracuseUniformHittingBlockExact ec5279d6102cc6bbff4e8771355f2678fd3a6482: finite residue-level hitting is not literal integer hitting.
- Algebra.Trit cc9e3829cff97d43c4750db6027a8f9671b4ec6f: native neg/zer/pos readout, not a replacement for proof-bearing observation.

Targeted donor audit, not exhaustive branch audit. Section82 exact ref and owner inventory recorded in preceding cut.

### Constructed

- HyperfabricIndexedDecisionQuotientExact: instantiate actual CoarseFineReopening, CoarseDynamicsClosure, CoarseConsumerFactorisation, ConsumerRelativeReduction and ExactResidualReopening. atCommutes/readCommutes on enclosed original histories; reach/avoid BIDI at the original clock; real HT.ConsumerClosedAt under Cube.Index; sameKeyFuture and sameKeyDepth. Consumer version fixed; independent depth/iteration are not conflated with time. No assertion that every cube face is instantiated. Trit readout retains proof-bearing input. Coarse certificate lifts to original all-horizon avoidance.
- HyperfabricFiniteNetworkCertificateExact: decidable finite list membership, all-member check, independently verified initial/closed/disjoint certificate, sound all-horizon exclusion. Candidate acquisition bounded by supplied budget; check finite target hit first, then certify closed region, otherwise preserve cumulative no-hit residual. Repeated state alone never authorizes exclusion. Finite barrier extraction and double-negation boundary are explicit.
- HyperfabricNetworkCertificateExamplesExact: infinite Nat growth contracts to one key for constant false target with full Nat residual; nontrivial four-key phase/enable quotient retains unbounded Nat; enabled reaches target, disabled excludes it by a closed region. Phase-only key fails future separation even when current target agrees. Actual Collatz barrier source reused; no duplicate stopping theorem.
- Unified.PNFHyperfabric imports example owner and exposes infinite growth exclusion theorem.
- Existing finite ranked stabilization theorem exposed; concrete finite partition rank proofs not yet instantiated in Agda. Independent executable mirror does instantiate finite-state stable partition construction and checks each successor/target class explicitly.

### Executed independent JS differential campaign

scripts/check_hyperfabric_network_decidability_20261201.js and scripts/receipts/hyperfabric_network_decidability_20261201.json.

All 4330 labelled deterministic graphs with 1..4 vertices and all Boolean target masks (17066 seeds); 84612 budgeted observations at horizons 0..n: 57458 positive, 19022 negative, 8132 unresolved, no false verdict. All 17066 full finite budgets resolved and matched direct reference. 17066 quotient comparisons; 129471 original path replay checks; 7282 refinement rounds, 143076 logical partition comparison/work units (not physical clock). Nontrivial infinite-growth phase fixture: 16384 checked transitions/readouts starting with residual 3^256. Literal Syracuse: every start 2..16384, 16383 starts, 56811 actual edge/affine identity checks, max first-descent horizon 105, exact finite barrier inequality for every fixture. No general Collatz theorem. JS campaign executed in connector runtime; no Agda kernel, native runtime or CI acceptance.

### Exact remaining gates

| Gate | Current cut | Remaining exact obligation |
|---|---|---|
| N6 | Whole-history BIDI quotient and actual indexed target closure source written | Kernel acceptance; instantiate all required governed cube faces, path-sensitive consumers and versioned producer refinement; no loss of original edge receipts |
| N7 | Finite candidate acquisition/checker and concrete infinite-fine inhabitants source written; exhaustive small graph campaign executed | Instantiate existing ranked refinement process with concrete finite partition canonical code/rank proof; verified completeness under finite enumeration; symbolic invariant acquisition beyond finite regions |
| N8 | Trit proof-status readout and retained exact residual source written | Signed positive/negative cancellation and zero-mode semiring on actual decision paths, boundary-conditioned join, separately charged discovery/reopening; native signed-radix state computation still U5 |
| N9 | Actual finite barrier adapter reused, literal finite campaign executed | All-start finite barrier source or same-start counterexample; extract exact literal survivor restrictions from existing sharp affine threshold/cocycle/frontier, not finite residue density alone |
| N10 | Focused owner files and unified import committed | Agda kernel acceptance (user local run), native runtime integration and resource accounting; external CM2 undecidability theorem still explicit premise |

No universal total Boolean observer claimed. A finite exact quotient supplied for an infinite source is useful, but universal effective acquisition of a halting-preserving finite quotient would contradict the existing model-relative undecidability transport. No P vs NP claim.
