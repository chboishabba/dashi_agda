# Sona-inspired transition geometry — recovery-first P0 (2026-12-04)

## Scope and attribution
Lunda-Cokwe and neighbouring peoples' Sona tradition: https://ich.unesco.org/en/RL/sona-drawings-and-geometric-figures-on-sand-01994 .
Paulus Gerdes, mirror curves and Lunda-designs; Chavey, computational mirror-curve constructions.
Lorenzo Traldi, extended Cohn–Lempel equality: https://arxiv.org/abs/0903.4405 .
DASHI contribution: the explicit same-carrier weld to SSP, retained orientation, the ramified mod-two operator, composable path summary and the proposed transition-word character realization. No claim of invention of Sona, mirror curves, circuit partitions or diagram algebras.

## Recovered owners
- DASHI/Combinatorics/TextileNFibreCalculusExact.agda and TextileFibreHyperfabricExact.agda: existing indexed textile paths, coarse/fine and typed incidence; braid crossings are not the same as unoriented matchings.
- DASHI/ComputerScience/BalancedTernaryC2C3DihedralCodecBridgeExact.agda and BinaryBalancedTernarySubcarrierExact.agda: SSP cycle, antipode, support/sign.
- DASHI/Core/CoarseFineRelativeFibreExact.agda: reopening and fine-sensitive consumer.
- DASHI/Foundations/Base369Ternary27HypervoxelFabricGeometryExact.agda: actual 27 carrier.
- DASHI/Moonshine/JMDDASHIThreeCResidualWeldExact.agda: JMD/DASHI character comparison, not an actual VOA intertwiner.
- PR #689: Base369Completion54SituatedTriadBridgeExact, Base369StableAlgebraicIdentityTowerExact, ProofFabricLocalCompatibilityExact, TextileDependencyGrammarProcessExact, Monster3BFiniteSchrodingerDeltaOrbitTransitivityExact; changed-file inventory recovered, full content audit still due.
- Lean branch agent/eisenstein-cm-point-endomorphism-maxcut-20261016, Integration/EisensteinJZeroPointCMExact.lean: actual j=0 point action; do not replace with coordinate-only model.
- Search of indexed master and selected branch/PR names did not identify an exact IAS or four-port owner; this is not exhaustive negative evidence.

## Source and acceptance
New source: DASHI/Combinatorics/Sona369TransitionFibreExact.agda.
- Four ports F2^2; each existing SSP trit translates by a distinct nonzero vector.
- Fixed-point-free involutions, injective direction chart, existing C3/C2 intertwined by ramified mod-two matrix (a,b)->(a xor b,a) and coordinate swap.
- Two-strand stack shape and closed-loop defect; 27-case associativity/cocycle proofs and full arbitrary-count stack associativity, exact support/sign reopening, typed support-only counterexample (vertical trace 2 vs cup/cap trace 1).
- Free diagonal C3 action on nonempty words via head, reversible head/normalized-tail chart and exact action intertwiner.
- These are source-written, not kernel checked; no Agda or Lean executable available in this environment.

Independent Python regression scripts/check_sona369_transition.py executed locally:
- 27/27 stack triples, direct port graph vs shape/defect.
- 19683/19683 3x3 periodic graph assignments, direct component count equals 1+nullity of the selected IAS matrix; histogram 8616,8232,2510,306,18,1.
- Support-only witness: all vertical labels vs one cup/cap, 3 versus 2 circuits (same support).
- Diagonal C3 orbits at lengths 1,2,3,6,9: 1,3,9,243,6561.
- These finite results do not prove universal Cohn–Lempel or traditional drawing admissibility.
- Local acceptance: python scripts/check_sona369_transition.py; run Agda on new module with repository include/library settings. No CI.

## Coarse whole solution
For a region with four boundary ports, summarize by (pairing, internally closed loop count); stack by (a,m)*(b,n)=(shape(a,b),m+n+defect(a,b)). The local cocycle plus natural-number associativity/commutativity gives associativity (source-written stackAssoc). For arbitrary cuts, retain a perfect matching on ALL boundary ports plus closed loops, not just a trit. Boundary arity b can require (b-1)!! distinct matching states; no blanket polynomial state-width assertion.

For an arbitrary four-regular graph, choose an Euler system and construct IAS=[I|A|I+A] over F2. Choose one column per vertex in the Euler-relative chart. Circuit count = c(G)+nullity(M). Rank is a consumer, not a complete representation. A connected graph with unrestricted transitions has an Euler circuit; constrained optimization and resource totality are separate.

## Explicit C3 character carrier
On T^n, n>=1, act by simultaneous cyclic shift. Every orbit has length three. The orbit chart is first coordinate plus n-1 cyclic differences; reconstruct by adding first coordinate. For n=9, 6561 regular orbits; ten copies give 65610. On two copies of T^3 (54 states), choose either trivial C3 action (3B-like) or diagonal shift (3C-like, 18 regular orbits). Linearize over C to recover (65664,65610,65610) and (65628,65628,65628). This realizes the known C3 character arithmetic on a constructed transition carrier, not Monster action identification. The naive diagonal S3 reflection on these words fixes one per copy and cannot yield the known 4372 trace. Need actual action on residual orbit labels; no claim of full S3 or VOA weld.

## P0 ledger
| ID | Deliverable | Status / exact next payment |
|---|---|---|
| S1 | Four-port matching / trit equivalence | Source-written injection and fixed-point-free involutions; arbitrary matching completeness theorem and kernel acceptance due |
| S2 | Elliptic 2-torsion | Finite mod-two action written; actual Lean map to O,(-1,0),(-omega,0),(-omega^2,0), prove all and addition, intertwine 1-omegaPointEndomorphism |
| S3 | Ramified tower | Recover existing ideal/adic owners; prove E[varpi^n] chart with carries and degree/kernel exactness; distinguish from componentwise trit group |
| S4 | Composition | Shape/cocycle and general Nat stack associativity source-written; arbitrary-boundary graph gluing theorem due |
| S5 | Consumer-relative residual | Local CF witness written, generalized cut/reopening and provenance-bearing actual textile/TypedHyperfabric instantiation due |
| S6 | IAS | Finite checker executed; universal Euler-system/interlacement construction, rank-nullity proof and independent certificate verification due |
| S7 | 369 carriers | Actual 27 constructor reused, free-word action and reversible normalized orbit equivalence source-written; length-indexed 729/19683 consumer maps due |
| S8 | 196884 | Existing C3 owner recovered; explicit regular orbit linearization, completion54 incidence compatibility and S3 reflection trace negative control; actual Monster intertwiner open |
| S9 | Restricted solver | Use graph Euler producer, exact split/join residual; constrained solver gain and width/resource bounds open |
| S10 | Consumers | Recover path-Hamiltonian, P vs NP and existing Rust SLR/LILA owners; actual integrations and separate native execution receipts open |

Do not classify missing source as absent until active and historical branches are audited. Proof leads development; development leads local acceptance. No new generic fibre or hyperfabric core, no asserted general P=NP result.

## S11 — documented story–geometry acceptance
See [documented fixture ledger](Sona369DocumentedStoryGeometryFixtures20261204.md) and scripts/check_sona369_documented_motifs.py. N07–N09 exact rectangular body counts and 729/729 rectangle cases executed locally. N01 raw screenshot negative control (1,0,0,1) vs published expected (1,0,0,0); clean-source transcription pending. Separate strand and complement graphs; semantic execution and cross-consumer native integration remain outstanding.

### S11.1 — Sambálu restricted inverse
Source-described local symmetry break reconstructed schematically; 81/81 central assignments, 162 raster cross-checks, unique selective-access monolinear candidate, finite factorization and semantic non-descent proof source written. See fixture ledger continuation and `scripts/check_sona369_rabbit_roundtrip.py`, `DASHI/Combinatorics/Sona369RabbitNarrativeExact.agda`. Original published-figure incidence certificate, kernel acceptance, native consumers and further stories outstanding. No historical-invention inference; original cultural and published prior art retained.
