# PNP external donor integration, 7 December 2026

Parent: [terminal three-leaf roadmap](PNPTerminalThreeLeavesConsumerExact20261203.md). All external owners retain original authorship. Johl Brown/DASHI: source ABI and cross-system proof boundaries. No donor kernel or CI run.

## Pinned source bodies inspected

CSLib Frontier pin [eb60e0d5](https://github.com/cslib-community/cslib-frontier/tree/eb60e0d5ae69374769ea3bbdb1f4424f6f8ba535). Apache-2.0, author names in source. Relative upstream paths below (not vendored).

| Path within CslibFrontier | Blob | Consumed interface / limit |
|---|---|---|
| Algorithms/WordRAM/ClauseCode.lean | 2985a8e115906eecf012a32c1dda07f189a0401b | litCodeBy, encodeClauseBy, injectivity, low-bit negation |
| Algorithms/WordRAM/DPLL/Program.lean | 121cfdea3154b2f1aa28d08826be2e055b27f14e | encode, answerWords, program |
| Algorithms/WordRAM/DPLL/Scan.lean | 1053dc6003448308e04b430b90af2587ece98a76 | scan_spec, 23 E_clause+9, memory unchanged |
| Algorithms/WordRAM/DPLL/Steps.lean | e20fdb5357ff6826658ee8a09d1a1ada03a419d8 | MemAt, TrailOK, StateAt, stepBody_spec |
| Algorithms/WordRAM/DPLL/Solver.lean | 4c319c366a26c7e87dc45fd7a4687d73290bad54 | program_spec, exponential search, fit condition |
| Algorithms/WordRAM/DPLL/Refutation.lean | 50f3e1d681a4377a7c6e9d30386286e6c398da9b | treeWords, decodeTree, programLog_spec, algorithm-specific pigeonhole expenditure |
| Algorithms/WordRAM/LRAT/Checker.lean | da9576e5c1718e53453ed06eaa14b11298db9b93 | program_spec, LRUP only, 60L+20W+21 instructions |
| Logics/Propositional/CNF/LRATKernel.lean | d02fd0ce58b5891a8113770f45a93375072fa4b5 | checkLRATKernel_eq_checkLRATRat, trie/bitmask; full RAT distinct from word-RAM LRUP |
| Computability/WordRAM/Turing.lean | bdc50d765c770bbc9735fb14f33d87555e52e644 | polynomial multitape simulation given charged width/input/time schedules |
| Computability/WordRAM/Turing/Overhead.lean | 58dcc3c298bec0ff288b9df9185250906eb128b0 | explicit degree max(3,d), sparse-memory cost, not near-linear one-tape |
| Computability/WordRAM/Turing/ListOutput.lean | 9c976b3c42e95c9c3dba1d85ee1030eea4faebbc | parked halts and output read; separate polynomial output-length hypothesis |
| Computability/Complexity/Problems/SAT/PolyTime.lean | 7b628a33572b6010986b040fd5d878bc90f369d2 | actual framed verifier, distinct variable occurrences, NP membership |
| Computability/Circuit/Boolean/NaturalProof/SelfReducible.lean | 583529fa8cac024d81a98c18058dd32cb9530ea1 | one-sided self-certifying SAT characterization; not circuit separation |
| Computability/Circuit/Boolean/IncidenceCNF/Dichotomy.lean | d4a00c724e473368eaf3ea793dd2f775bfce298a | conditional PortsHCBound or NoPortsCutBound; syntactically multilinear/read-once models |
| Computability/MCSP/SharpMagnification.lean | 557c284e81e3bda9060cadf6cb41d2e083bd7343 | Chen–Li–Yang CCC2022, finite explicit obstructions, probabilistic full B2, hash bootstrapping |
| Computability/MCSP/CommunicationCut.lean | 1e2beb780bf4525eea1a3f295b8bfb44f3e1b49c | equality restriction at quadratic cutoff, balanced fixed cut and crossing wires |
| Computability/MCSP/AdaptiveWitnesses.lean | aa560931a47e884c2b6b693c354daff0a813082d | quadratic-cutoff YES completions after pins, 159 at arity 32; outside pair may differ |
| Logics/Propositional/Algebraic/PolynomialCalculus/MultilinearPCR.lean | c037e3796ed1d9c91763af23eca0f9bc3a1a396e | explicit squarefree literal quotient, 3-point local algebra, restriction degree; distinct from strict PC3 |

PEqualNP [4db4bf95](https://github.com/open-goat/pequalnp-proofs/tree/4db4bf951404b36631eab8311508cfb712268273): actual path lean/PEqualNP/Defs/ProofComplexityPC3.lean (blob 1d5228e2a0fb95c60c26f72778362bb838766b12), PC3Derivable strict unreduced degree, field and edge axioms, generalized Mycielski. Outside/L_clb_256.lean (blob 07753b08b2eb9d0bcf7b36715f8839df0010f39c) is a finite circuit minimum with packed tree receipts, not asymptotic separation. Original compare returned 293 Outside paths (218 L_clb, 74 L_lib, 1 L_gct) and seven other paths. Ancestor range comparisons of 50 commits are still capped at 300; recursive census attempt hit connector tool-call limit. Full changed-path census and proof-body ingestion remain OPEN.

Anthropic [6bb031d7](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b): isp-hilbert-spaces/Minimal/Main.lean (3d2e98aacf4a9f2d23d56b464c68e822aefcf7b5), Minimal/Tower.lean (6416c740f4040674cbdf41d1b4fa95e1cc82d5f2) expose bounded operator invariant-subspace statement and reach/split tower; theorem bodies source-inspected only, no independent validation or complexity transfer. lattices/ConsistencyDefs/Turing.lean (d1ff80d268a9ba15e8a362a44e64f3e1b77d3597) uses Mathlib TM2 multi-stack and time/space outputs; not CHMY's machine. lattices/PaperDetails/Common/Alg/Logged.lean (10a277923aafc682787741f6fcc12c7303956cc5) logs actual calls/answers across bind/loop, reverse chronological; CoherentCalls.lean (64f16d369f8a5c8945dd429b189dd6edafad8a40) has explicit state, oracle calls and per-register Once restriction. Nine-commit compare from 16a5ce41 still capped at 300. No lattice-wide proof audit. Six other pins remain as §93, no rollback or external writes.

## Executable weld: exact literal source and negative log

[ABI and replay campaign](../../scripts/check_pnp_cslib_wordram_abi_20261207.js), commit 2790e8d0. Original input words are N :: flatten(length :: literalCodes). Literal l maps to 2(abs(l)-1)+sign. Original unary bitstream decoding preserves all syntax and rejects malformed streams. Every positive answer is independently validated. Bare [0] remains UNKNOWN. Refutation words [0, preorder...] have original clause starts at physical address 2; T=word-count+1. Leaf must address an actual original clause and every literal must be falsified by the current path. Branch word T+2v+b tries polarity b first, opposite second; reject repeated path variables, out-of-range variables, truncation, extra words and missing addresses. Do not import the donor's internal total clauseAt fallback [] into an untrusted parser. Soundness: induction on full binary tree, every assignment compatible with path extends exactly one child and reaches a falsified original clause; root pins empty. Logical cap refuses without publishing EMPTY.

Executed V8 against actual fetched original mixed-source K.valid: 640 ABI formulas, 20400 witness comparisons (3551 accepted,16849 rejected),6400 malformed controls. Independent exhaustive tree producer (not external DPLL run) checked 616 source formulas,239 negative trees,377 inhabited,331 tree nodes,485 malformed controls and239 zero-budget refusals; true-first polarity and real versus missing empty clause explicit. Lean original encoded owner at https://github.com/chboishabba/dashi_lean4/commit/5d846808e385ac7c1ed756718d60a6a92a201316 and original tree semantic proof at https://github.com/chboishabba/dashi_lean4/commit/f4ae65cd0bfd6babb41f2b49044eafce1591435d. Native proof bodies unrun; not yet an end-to-end verified binary decoder or actual donor execution.

DPLL program_spec has 2^(d+1)(37E+62)+10N+14 instructions, fit E+5N+3. Logging variant 2^(d+1)(60E+78)+10N+15 with larger fit. PHP lower bound only for programLog. List output model length <=N+1; explicit-inventory grade counts N, unlike compressed arbitrary binary IDs. Negative logs may be exponential; cannot claim polynomial output. Multitape word simulation costs O((T+1)((n+T+1)(w+1))^max(3,d)) plus conversion/budget; do not transport to near-linear one-tape CHMY. Need actual linked dependency build and proof of typed CNF equality to donor, LRUP proof adapter and literal physical compiler. No Lean kernel execution.

## Strict PC3 versus quotient arithmetic

[SymPy fixed-point test](../../scripts/check_pnp_strict_pc3_boundary_20261207.py) ecd6dee8, independent local equivalent code executed. Over F3, f=x²+1 and g=x³-x are inconsistent; strict cap2 excludes g, and all lines are scalar f, since nonzero f multiples cannot be multiplied by x within cap. Strict cap3 derives x*f-g=2x, then x², then 1. Reduced cap2 silently uses g when reducing x³ to x. Exhaustive closure sizes 3 and 81; no cap2 refutation, cap3 and reduced cap2 refute. Native coefficient rule proof in original Lean F3 owner https://github.com/chboishabba/dashi_lean4/commit/b336daaf49387c75ea0c04d8deabb2059dd003a7, no native run, full external PC3Derivable theorem transport remains open. The existing DASHI reduced geometry remains legitimate, but strict degree or size lower bounds cannot be transferred without paying unreduced operations.

## P0 decision and acceptance

C1: retain §94 exact functional hard carrier, no solver-wide polynomial guarantee. C2: literal word ABI and negative receiver implemented; actual donor dependency integration, clock and ordinary-machine lowering remain. H1: use CommunicationCut equality restriction, AdaptiveWitnesses pins/pair and sharp magnification as source-family candidates; quadratic threshold and fixed-cut / full B2 conditions do not pay CHMY small-threshold, adaptive all-machine theorem. H2: reuse word-RAM step induction, list-output wrapper and bounded conversion; physical one-tape clock open. S1: programLog and §94 enumeration bounds only on selected algorithms. Native statuses partialPaid/sourceBacked, terminal leaves open. No external proof submission. Next: pull full donor source inventory in manageable ranges, inspect remaining relevant changed proof bodies, bind dependency versions, test actual donor-to-original replay with native kernels when authorized.


## 9 December 2026 — focused §137 donor recheck

Checked actual current default-branch commit listings for the three named primary donor repositories. PEqualNP remains 4db4bf951404b36631eab8311508cfb712268273, Anthropic remains 6bb031d7ecd6f25331359cd20e5d4333f389da9b at retrieval. CSLib Frontier advanced to [0505b95c](https://github.com/cslib-community/cslib-frontier/tree/0505b95c532213b85acc14caadc0d9c14c01f243). Retain previous reproducible pins; this is a targeted source audit, not a dependency bump, full corpus census, donor kernel run, or acceptance. Six other historical pins were not enumerated by the available §93/§136 material; no fabricated identities or current checks for those.

Actual new source bodies inspected at that CSLib candidate:

| Path within CslibFrontier | Blob | Relevant exact scope |
|---|---|---|
| Logics/Propositional/Algebraic/PolynomialCalculus/TseitinCharacteristicSeparations.lean | c63459086c262e8c4c42084a4ac5da17e558c026 | Samuel Schlesinger; graph-level PC and PCR monomial size bounds over fields char != 2; explicit separation from char-2 PC/PCR/NS for bounded-width Tseitin CNFs |
| Logics/Propositional/Algebraic/PolynomialCalculus/TseitinCharTwoResolutionSeparation.lean | 9bc5b34d9b60c29f27142abe3fb2646062e1154f | Samuel Schlesinger; quadratic PCR char-2 refutations vs exponential resolution on specified expanders |
| Computability/BranchingProgram/PaddedEpochColoring.lean | 31c9b75328f05a8d39280fa58c246b2c32a19502 | Karn Seth, contributors, Samuel Schlesinger; padded epoch moment ratio and sharpened time-space cut bound |
| Computability/BranchingProgram/SemanticVsSyntacticReadKPincer.lean | e827e9e7f49b16b2e23531d61188d57c5c4eab3e | Samuel Schlesinger; deterministic semantic read-one equals syntactic read-one, explicit five-node read-two counterexample, restricted all-k nondeterministic separation |
| Logics/Propositional/PseudoBoolean/KnapsackLayeredEngine.lean | 56022c2db6c81cc2cf6c7dd67bf3ec471d53194d | Matthew Doty, Samuel Schlesinger; layered reification, forward/backward dead-state and RUP proof emission |

The PC theorem exists_tseitin_pc_charTwo_vs_ne_two_exp_separation quantifies n >= 8784000, m <= 120 n, CNF length <= 2^120 n, clause length <=120. Char-2 proof size is at most (2^240 n)^2+121(2^240 n); other characteristic field PC monomial size is at least exp(n/(480*72000^2)). PCR uses the twin-variable encoding and lower denominator 960*72000^2; separate NS transport. This supports retaining both F2 and F3 proof carriers; it does NOT show our F3 chart or unrestricted SAT solving has this lower bound. Classical sources: Buss, Grigoriev, Impagliazzo, Pitassi (2001), DOI 10.1006/jcss.2000.1726; Impagliazzo, Pudlak, Sgall (1999). Actual source-to-CNF encoding/strict degree and monomial count transport remain obligations.

PaddedEpochColoring.exists_padded_twoColoring_min_ge: nonempty epoch sets E(i), |E(i)| <= d_max; ordered disjoint-pair count D. Padding each to d_max yields E[A+B]=2|V|2^-d_max, E[AB]=D 4^-d_max. Ratio via AB <= min(A,B)(A+B) gives a coloring with both feet at least ceil(D/(2|V|2^d_max)). The original proof uses integer rounding and deletes private padding. This is a useful upgrade to H1/H2 cut accounting on the admitted query model. cauchyQuadForm_timeSpace_sharp_log_lower_bound: odd prime p >=4m^4, exact Cauchy quadratic form over ZMod p, finite branching program time T and size <=2^S; m log2(floor(m/(S+1))) <= T + m(5 log2(floor(T/m)+4)+12). Not a lower bound for arbitrary Boolean SAT or an ordinary tape compiler.

SemanticVsSyntacticReadKPincer: deterministic read-one collapse cannot be promoted to read-k at k>=2; explicit counterexample establishes the missing semantic-to-syntactic weld. hamPathIP semantic read-one NBP has <=96m^4+7 wires; for k>=1 and m>=2600*4^k, any syntactic read-k NBP computing either polarity obeys 2^(floor(m/(2600*4^k))-1) <= (wireCount+1)^(4k^2). Retain quantified model; no automatic arbitrary-machine lower bound. Classical Wegener, Borodin/Razborov/Smolensky and Jukna credited in donor.

KnapsackLayeredEngine reuses a VeriPB proof-log runner with explicit node reification, transition and domain-removal proofs. Candidate donor for C2 portable source replay; our receiver uses exact cover and selected-core DAGs, not a knapsack instance by fiat. Need actual original-factor-to-PB reification, explicit proof-log cost, dependency and checker acceptance. Not yet adopted as executable code.

Decision: no terminal promotion. Prior donor pin bodies retained. New focused source audit complements [§137](../proofs/PNPPublicationPackedCore20261209.md); the empirical receiver remains the original Boolean consumer. 


## §138 — reuse-first Tseitin/Pincer reconciliation (9 December)

The user correctly points to prior Tseitin work. Reopened actual master source at 78b77e939ce81ebdc958243e8294ac20bc1670af:

- [OpenAIMathSharedTseitinGateCNFExact](../../DASHI/Research/OpenAIMath/OpenAIMathSharedTseitinGateCNFExact.agda), blob d65ec605897a555fdc6e27683bc3341ea768ab90: local three-bit gate CNF sound/complete, placement, gate-output forcing.
- [OpenAIMathSharedTseitinUniqueExtensionExact](../../DASHI/Research/OpenAIMath/OpenAIMathSharedTseitinUniqueExtensionExact.agda), blob 0b33c1c569a20af24daab34289aebe24f890198e: unique auxiliary gate values on finitely used coordinates.
- [OpenAIMathFiniteSupportedTseitinModelsExact](../../DASHI/Research/OpenAIMath/OpenAIMathFiniteSupportedTseitinModelsExact.agda), blob 43b1cacd59e3d53f815be269199b38804653b065: actual finite supported count, chronological gate identity and original compiled CNF model count.
- [OpenAIMathOriginalOptimizedSATDecisionBitExact](../../DASHI/Research/OpenAIMath/OpenAIMathOriginalOptimizedSATDecisionBitExact.agda), blob dca75601d188ea548f37e1541622cae8e272dd55: original/optimized/creation-order SAT bit from count.
- [PNotEqualsNPDiagonalizationSourceAtlasExact](../../DASHI/Mathematics/Complexity/PNotEqualsNPDiagonalizationSourceAtlasExact.agda), blob 471580e0b8b724c51339df1e88c37663a811a7e2: Tseitin historical attribution, no lower-bound authority from bibliography.

These are the definitional Tseitin/Cook-Levin gate and counting owners and must not be reimplemented. Distinguish from graph-Tseitin odd parity charge contradiction and its characteristic-specific proof-system size separation; that donor theorem is not paid by a parsimonious gate encoding. The source owner PNotEqualsNPBranchingProgramSourceAttributionExact at #1040 aa40c276b7a3569fb7123b0fb945972fcb157b7d covers Li/McKenzie read-once, Bollig/Wegener ordering and Jones self-reference attribution, not the semantic/syntactic read-k pincer proof. Scoped default-branch code searches across dashi_agda/dashi_lean4 for Pincer, SemanticVsSyntacticReadK, IsSemanticReadK, tseitinFormula and TseitinCharacteristicSeparations returned no exact named match; targeted PR file lists and commit searches checked, no comprehensive branch/vendor census. Do not conclude absolute absence. No duplicated donor files, external pin changes or kernel claims.

The actual §138 proof cell reuses the canonical factorisation spine and #1559 shared replay/certified cut/operation receipt owners, see [proof](../proofs/PNPProofReceiptCell20261209.md). The existing source carrier and acceptance boundary remain unchanged.


## §142 — Represented matroid global boundary discovery
The current algebraic connectivity dimension is the standard represented-matroid cut parameter (up to width convention). Hliněný–Oum DOI 10.1137/070685920, Jeong–Kim–Oum DOI 10.1137/19M1285895, Choi–Korhonen–Oum arXiv:2605.14428v2, revised 13 July 2026. The latter establishes fixed-parameter width discovery/refusal in O_(k,F)(n^2)+O(n^omega) for square representation; no bound on unbounded k. Reuse existing syndrome_fold for actual global cut label tables and original Boolean lift transport; the current recursive receiver only tries bounded local source-derived candidates. Dense tested d126/110 not a minimum-width certificate. The original Hall theorem now has a source-blocker specialization in existing PNPOriginalHallPigeonholeExact, reusing master pigeonhole donor at current base. See [§142](../proofs/PNPRecursiveSections20261209.md). Scoped Lean searches did not find an exact Hall/branch-width/F3 syndrome owner; no Lean changes or kernel acceptance claim.

## §143 — Checked global branch-decomposition consumer

The Choi–Korhonen–Oum fixed-parameter result was reopened at arXiv:2605.14428v2 (revised 13 July 2026), O_(k,F)(n^2)+O(n^omega) for square finite-field representation; rectangular standard-form overhead separately stated. Existing syndrome-fold consumer now admits an original-column binary donor tree, verifies exact active-leaf coverage, computes global complementary width from one projected original kernel and retains original Boolean section tables. The 2^d information-set bound sharpens the earlier 3^d field-label enumeration; root proof independently reopens direct complement span. Local balanced candidates are not the external algorithm; full donor discovery/adoption remains unpaid. Early refusal of two candidates at rank>=4 under width cap3 is not a certificate of global minimum branch-width. No external code import or universal theorem claim. [§143](../proofs/PNPGlobalKernelDecomposition20261209.md).
