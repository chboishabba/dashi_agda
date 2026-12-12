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

### S11.2 — situated story, dialectic and trialectic consumer weld (2026-12-04)

Recovery-first donors inspected on master: IndigenousKnowledgeStoryTwoEyedSeeingBidiExact, KimmererTwoEyedSeeingInterpretationBoundaryExact, KimmererNarrativeMetaphorCalibrationExact, RelationalEpistemicProcessSourceBridgeExact, SweetgrassCarrierSpine, ArgumentResponseNonGeometricOppositeBidiExact, ExperimentalOutcomeOrientationBackpropagationBidiExact, DialecticInvariantGeometry, TrialecticBoundaryFaceNonfactorabilityExact, TrialecticAttachedTwoCellExact, TrialecticObserverMatrix369Exact. Preserve their original ownership and source boundaries. No general Indigenous epistemology, no cultural equivalence or author endorsement asserted. Two-Eyed Seeing belongs to Mi'kmaw Elder Albert Marshall and its documented co-learning context (Bartlett, Marshall & Marshall 2012, DOI 10.1007/s13412-012-0086-8); Kimmerer and Yunkaporta separately own their published works. Sona practitioners and Gerdes retain their distinct cultural and mathematical contributions. Existing JMD/DASHI attribution as before; no new JMD contribution claimed. User supplied the cross-domain direction; DASHI owns new finite constructions.

Source: DASHI/Combinatorics/Sona369SituatedDialecticWeldExact.agda. On the N01 schematic classifier, the two access demands are predicates, not logical complements. Common is intersection, not consensus or normative permission. For all 81 states, demand class counts (neither, B only, C only, both) = (36,18,18,9); on the 16 monolinear states all four classes have count 4. Actor-site exchange preserves strand count; the trit antipode of the rabbit state grants no access and yields two circuits, whereas exchanging B/C grants C access and keeps one circuit. Executed finite classifier regression locally, not a fresh source-image or polygonal acceptance. The new script is scripts/check_sona369_situated_dialectic.py.

Source-written proof candidates: common invariant and disagreement corridor using original DialecticField; role exchange involution and strand count; explicit response non-descent on unchanged geometry (challenge evidence vs accept with qualification); collective face non-descent on same geometry plus same dyadic boundary via existing attached two-cell; generic context reopening, and process interface returning retained context, accessibility, proposed response, and diagnostic target. These are not claims that the synthetic reciprocal/coercive face is the attested Sona interpretation, or that a role permutation is a planar isometry. No authority or permission inferred. The process interface does not validate the proposed response. Kernel acceptance not run.

Next: actual situated source schema and independently governed annotation; native SLR/PNF typed event and role transport; hunter/dog triadic witness with source-supported contributions and counterfactual compensation, not a forced moral; observer calibration across held-out motifs for LILA; retain stance, evidential diagnosis, geometry, authority and cultural context independently. Full geometry-source certificate and formal acceptance still outstanding.

### S11.3 — N02 hunter/dog/owner
Source text and reproduced figure inspected; two explicitly named point alignments for three narrative actors. Portable event/precedence fixture, original owner imports, finite temporal and triadic marginal controls executed locally, proof source committed. No inferred cultural interpretation or counterfactual outcome. See documented fixture ledger; next active native Rust event owner attachment, actual drawing trace and independent acceptance, N03–N06 and cross-story calibration. No kernel or LILA training run.

### S11.4 — N03/N04 recurrence and directional reciprocity
Source text/labels recovered; portable fixtures, non-descent source and finite local controls committed. Native chronology/event-discovery test source in [SLR PR #84](https://github.com/chboishabba/slr/pull/84); Rust execution, source-byte admission, active branch integration, periodic/event-triggered representation, actual geometry trace and LILA calibration outstanding. Next N11 report vs event, N05–N06 actual geometry transcription, then independent cross-story observer transfer. See documented fixture ledger; no kernel, native run or CI claimed.

### S11.5 — mathematical visualization atlas (2026-12-08)

The original executed generator from the chat artifact is now committed byte-for-byte as scripts/generate_sona369_visualizations.py (Git blob 3635ead55ba06852aae5677c3353f89424a35ed3). Four original SVGs are archived in Docs/visualizations/sona369/; their Git blob IDs were independently matched against the original files. To regenerate PNG/SVG outputs without cluttering scripts/, copy the generator into a local output directory and run it with Python, NumPy, Shapely and Matplotlib. The raster exports and ZIP are regenerable/distribution artifacts, not committed binaries. No image-generation model is involved.

Local rerun 2026-12-08: 81/81 configurations, circuit histogram {1:16,2:32,3:24,4:8,5:1}; 16 monolinear access vectors; labelled tetrahedral orientation +16/+16/-16 and squared distances all 8; 361/361 numerical tight-binding spectral and gauge checks. These are finite model checks, not cultural-source digitization, molecular electronic-structure calculations, continuum Yang–Mills results or kernel acceptance. Spatial reflection, role exchange, local signed transition inversion and synthesis remain distinct. Attribution: original Cokwe/Lunda and neighbouring practitioners, Gerdes's reconstruction, classical stereochemistry and tight-binding/Peierls prior art; DASHI owns the derived comparative visualizations; existing JMD contribution boundaries unchanged. No CI initiated.


### S11.6 — complete access inverse and coalition-control weld (2026-12-08)

Recovery audit: prior Sona head a4c5c6b34aa2f6d734f418491a64dd7531c9d298 owns the actual polygonal classifier, witness for one selected rabbit demand, and 81-state/16-monolinear controls. Agnotology PR #1586 owns situated audit, face join, admissible face successors, synchronized traces and nondeterministic one-step matching. Master KnowledgeProcessingSovereignCaptureExact owns actor-independent access; KnowledgeCaptureSecondThirdOrder20261101Exact already owns the coalition countermodel and concrete independent pair routes. Do not create another capture ontology or face join.

New source Sona369AccessCircuitInverseExact: exact positional split mask reopens the existing access observation on all 81 states; constructive monolinear section for all 16 demands, unique on the one-circuit fibre. Access AND total circuit count still collide on different split positions. For k splits and a open positions the exact fibre consists of all k-subsets of the 4-a unopened sites, with size binomial(4-a,k); finite inverse enumeration executed (81 roundtrips, 80 possible access/count queries including empty fibres, 48 nonempty, maximum size 6). The combinatorial count is derived by the explicit subset bijection; Agda source pays section/reopening/uniqueness, not a generic binomial cardinality theorem.

New source Sona369CoalitionAccessWeldExact: on the existing synthetic route fixture label B,C,D,E cloud1,cloud2,local,peer. Refine the existing CoalitionIndependentRoute with the actual Sona access predicate. Exact BIDI result: escape for all three declared two-controller coalitions iff E and D are open and at least one of B,C is open. Reverse-synthesize (1,0,1,1) via the existing monolinear section; predecessor also has one circuit but fails coverage. Even all four open cannot pay the all-three coalition escape. Independent finite mirror actually executed: all 81 charts, 5 pass pair coverage, 3 monolinear pass, minimum 3 opens. No general political diagnosis, actual route or authority receipt, or historical equivalence inferred. The four labels and controls are invented fixture semantics inherited from the existing capture owner; they are not a traditional meaning of the drawing. Actual route feasibility, joint control, permission, cost, and remedy delivery remain distinct obligations.

Checker scripts/check_sona369_access_circuit_inverse.py includes optional --geometry replay through the ORIGINAL polygonal owner, B,E,C,D embedding order versus B,C,D,E semantic order. Independent local arithmetic/coalition mirrors executed; optional imported polygonal replay and Agda native acceptance NOT executed in assistant container. No CI. Source commits 690e874547f34451167ea2db484e2a2c1a5094ec, ef9758cd51c93d8ee0ca25066d33069b8f44fdb6, de74b9e86fbbb445c18854b35adb3107c571d298, 04fc3af9d5dbb386f406666185bc3ccdc8d2f27d.

Historical comparative lane (new source locators, no asserted genealogy): Eloquent Peasant text, Berlin P3023/P3025, Middle Kingdom; https://www.ancientlanguagesproject.org/middle-egyptian/texts/eloquent-peasant and final petition/decision https://www.ancientlanguagesproject.org/middle-egyptian/texts/eloquent-peasant/24 ; philosophical scholarship DOI 10.1080/09608788.2013.771609. Hammurabi law 5, comparative cuneiform/translation locator https://ehammurabi.org/law/5 ; restricted recorded-judgment alteration sanction, not a general penalty for judicial error. Rekhmire/ancient judicial impartiality scholarship https://ouclf.law.ox.ac.uk/2026/03/19/judicial-independence-the-judge-as-a-third-party-to-the-dispute/ . These locators support a pre-Athenian accountability comparison, not a proof of ancient Sona date or an Egyptian/Arabian-to-Greek transmission chain. Preserve source-language, narrative vs enacted law, and historical vs contemporary distinctions. No source-byte/cultural annotation admission claimed.

Whole-system remaining P0 (scope: Sona/governance narrative weld; do not expand the physical/Monster work as a prerequisite for the governance lane):
- S11 governance geometry: exact schematic access inverse and synthetic coalition BIDI now source-written. Pay independent polygon receiver replay, kernel checking, generalized route inventory/finite budget certificate and query-specific actual remedy receipt.
- S11 source/semantics: exact published-figure incidence, byte/span attribution, N01 unresolved screenshot, N05/N06 actual source traces, independent story annotations and held-out transfer; attach N02–N04 through SLR PR #84 native owner, not new Python product semantics. Historical source admission and actual institution evidence remain external.
- S1–S10 retained original obligations: arbitrary perfect-matching completeness, true elliptic 2-torsion map and ramified tower, general boundary matching gluing, cut provenance, universal IAS proof and certificate, length-indexed consumer maps, actual Monster action (not character coincidence), restricted solver bounds and native consumer receipts. Neither four-port nor governance results pay these.
- #1586: reuse original admissible face successor/matching owners; exact finite nondeterministic quotient producer (powerset language not just bisimulation), independent acquisition/authority receipts, measured control and remedy delivery. No new conditional wrapper counts as closure.
- Acceptance ordered: proof-source integration → local Agda kernel + Python finite reference controls → SLR Rust proof-bearing native integration → actual source/consumer/empirical runs. Source-written is never reported as kernel accepted. User runs native acceptance; no GitHub CI.
