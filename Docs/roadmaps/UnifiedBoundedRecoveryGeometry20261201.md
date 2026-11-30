# Unified bounded recovery geometry — 2026-12-01

## Endpoint and authority

Extend the existing RSA/Shor and lattice verification programme; do not create an alternative cryptography stack. One consumer-indexed residual architecture should compare homogeneous kernel, noisy affine, periodic/group and finite constraint recovery while keeping domain-specific witnesses, assumptions, representation sizes and costs distinct. Research uses mathematical and synthetic fixtures; standards conformance and defensive evaluation are separate from any operational security claim.

Base audit: master c67d5d0e51f98d6171e77f440ddacc717a3201d8. No CI or proof-kernel execution in this cut. Source-written is not kernel-accepted.

## Reuse-first donor inventory

| Owner | Reuse / boundary |
|---|---|
| DASHI/Crypto/MLWEKeyStateResidualExact.agda | NoisyLinearKeyState, CandidatePlausible, correctResidual, uniqueness separate from search |
| DASHI/Crypto/MLKEMNoisyReopeningExact.agda | PublicFibreCollision and authorised provenance reopening; toy is not a production security instance |
| DASHI/Crypto/ComputationalCandidateFibreExact.agda | Exact versus plausible fibres and explicit inverter/cost |
| DASHI/Crypto/FiniteMLWEListDecodingGeometryExact.agda; FiniteMLWETransitionGeometryExact.agda | Finite list-size and traversal controls; no asymptotic inference |
| DASHI/Crypto/MLKEMFIPS203SourceExact.agda; MLKEMFIPS203SearchGeometryExact.agda; MLKEMNTTDataflowCouplingExact.agda | Existing Kyber/ML-KEM source and structured module/NTT work. Reuse rather than rebuilding |
| Docs/support/reference/BlueTeamNTTPriorObservationRound17.md; PR #549 | Kyber and Dilithium references. Search for ML-DSA, Dilithium, Module-SIS and short integer solution found no dedicated ML-DSA/Module-SIS owner; absence is not established across every branch |
| DASHI/ComputerScience/RSA260BidiKrylovReachableRankExact.agda; RSA260BidiKrylovFiniteHorizonSaturationExact.agda; PR #972 | Reachable rank and saturation schema, distinct from norm-bounded integer kernels and graded polynomial ideals |
| DASHI/Crypto/ShorProgram.agda; PR #1000; #1006 | Recovered order, finite amplitude and observation machinery, producer/verification/cost firewalls. Reaudit current head rather than restating old Q1–Q3 debt |
| DASHI/Core/ConsumerIndexedResidualRefinementExact.agda; DASHI/Moonshine/JInvariantRiemannObserverResidualSufficiencyBidiExact.agda | RH fine-defect strictness, determinant-consumer descent, necessity of distinguishing relevant collisions; exact same consumer needed |
| PR #1546 at 7521898fcc4a0aa135a7e278550cadce28ff8c85, DASHI/Foundations/BishopPiDecimalOrbitResidualExact.agda | Actual within-orbit and between-orbit signed discrepancy decomposition; not a cryptographic noise distribution. Import only after compatible merge or explicit source weld |
| PR #1546 BishopChudnovskyAdaptiveDyadicWindowExact, BishopPiDecimalDyadicCarryExact | Candidate exact interval/quotient carry donors; inspect theorem bodies before reuse |
| PR #1548 / Lean #119 | Costed residual and SAT coverage frontier; reuse schema but no universal algorithm coverage implied |
| Base369Ternary27SpectralGeometryValidation; E8/Leech geometry | Candidate signed coordinates, norms and symmetry. Need exact norm-preserving map and consumer diagram; equal cardinalities are insufficient |

## Phases, deliverables and gates

| Phase | Deliverables | Acceptance |
|---|---|---|
| P0/D0–D2: same-carrier verification | ErrorPredicateWeld; exact retained-coordinate reopening; bounded fibre/short-kernel certificate; literal F5 cubic regression; validation root | Forward/reverse predicates, reopen equality, nonzero and norm checks; focused kernel acceptance pending |
| P1/D3: donor consolidation | Inventory precise source/branch ownership for SIS, Ring-SIS, MSIS, LWE, Ring-LWE, MLWE, SVP, CVP, BDD, RSA, DLP; standards mapping FIPS 203/204, distinguish SelfTargetMSIS | Ring/module laws, coefficient embedding, norms, provenance and model identities explicit. No duplicate implementation |
| P2/D4: noisy observer and signed decomposition | RH consumer sufficiency/collision theorem and pi within/between residual accounting, exact finite noise alphabet and signed modular wrap handling | Both directions on the same object; counterexamples when an observation loses relevant coordinates; independent source receipts |
| P3/D5: graded algebra and rank | Audit classical finite-error polynomial encoding, graded quotient and shadow/rank claims in the screenshot and Kothari et al.; compare proof obligations to RSA rank saturation | Independently establish or reject each lemma with field, characteristic, sample law and dimension hypotheses; rank saturation alone is not norm recovery. No operational decoder supplied |
| P4/D6: geometry / compression | Compare direct coordinate representations against 3–9–27 factorisation, E8/Leech norm candidates and shared-child residuals on small synthetic mathematical fixtures | Commuting consumer maps, norm fidelity, exact decode-back, collision counterexamples, total representation size including receipts |
| P5/D7: execution models | Separate classical, quantum and verification receipts; account for input encoding, sample generation, preprocessing, memory and certification | No free oracle; distinguish upper bounds, observed timings and hardness assumptions; no production cryptographic claims |
| P6/D8: cross-programme | Cross-reference #1548 and #1546 and RSA/Shor, share exact residual sufficiency and cost obligations | No SAT lower bound or P=NP conclusion from special-family recovery |
| P7/D9: acceptance | Local independent exact fixtures, Agda/Lean checks at exact commit, roadmap receipt and attribution ledger | User runs local verification; no CI; record failed or blocked steps, not only successful ones |

## Current cut

D0–D2 source-written in BoundedRecoveryResidualWeldExact.agda and BoundedRecoveryResidualWeldRegression.agda; UnifiedBoundedRecoveryValidation.agda is the narrow import root. The proof of retained-observer sufficiency uses the existing RH-style generic consumer theorem. The F5 regression proves both directions of x^3=x iff x is in {0,1,4}; it is not a generic prime-field proof, a decoder, or ML-KEM parameters. ShortKernel requires both the norm bound and nonzero proof; actual module arithmetic and efficient discovery are not constructed. Remaining P1–P7 are not promoted.

## Attribution

Sanjeev Arora and Rong Ge, New Algorithms for Learning in Presence of Errors, ICALP 2011, https://doi.org/10.1007/978-3-642-22006-7_34.
Oded Regev, On lattices, learning with errors, random linear codes, and cryptography, STOC 2005, https://doi.org/10.1145/1060590.1060603.
Robin Kothari, Tony Metger, Ryan O'Donnell, Noah Shutty, Kewen Wu, Exponential quantum speedup for F3^n-Subset-Sum? Or, rigorous classical algorithms for Binary-Error LWE, 2026, https://arxiv.org/abs/2609.40321. Binary-error prior art, not authority for the screenshot's cubic extension.
NIST FIPS 203 https://doi.org/10.6028/NIST.FIPS.203 and FIPS 204 https://doi.org/10.6028/NIST.FIPS.204; underlying Kyber/Dilithium contributors retain their original attribution.
Peter W. Shor, Polynomial-Time Algorithms for Prime Factorization and Discrete Logarithms on a Quantum Computer, https://doi.org/10.1137/S0097539795293172.
Screenshot cubic theorem: author/version unverified; do not attribute to DASHI or claim published acceptance. Existing DASHI/JMD donor ownership and external proof provenance remain with original owners; this cut is a local composition, not ownership of their mathematics.

## Cut 2 — same-carrier signed block residual (2026-12-01)

D4 source-written: `DASHI/Crypto/ModularSignedBlockResidualExact.agda` specializes Paper 9's signed orbit identity to the existing FiniteMLWEVectorLabExact.Z5 and Error2. Centered representatives are encoded by r+2. The actual candidateResidual feeds the block theorem, not a replacement lab. For a block of size k and code mass C, the exact cross-added equality k*c+(C+k*t)=k*t+(k*c+C) represents k(c-t)=(kc-C)+(C-kt). Its quantitative form is k*absDiff(c,t) <= absDiff(k*c,C)+absDiff(C,k*t). Offset cancels; no independence or mean assumption. Generic Nat proof, finite chart injectivity and 25 wrap witnesses are source-written. RH consumer refinement is instantiated: equal mass on e01/e10 does not identify the local residual; signed mass plus first coordinate separates Error2. Modular mass also collides across distinct signed sums (4 and -1). No discovery algorithm, distribution, ring/module lifting or asymptotic compression theorem follows.

P2 now has a concrete same-carrier theorem and negative controls. P3/P4 remain: prove general odd-q lift/wrap laws and higher-block norm/receipt equivalence on actual module coefficient carriers; audit graded-rank mathematics independently; compare full representation cost. P7 pending exact-head kernel acceptance. No CI. Paper 9 source blob and pinned branch recorded in the new owner; no import of unmerged Paper 9 branch.

Independent local arithmetic receipt: 127,352 assertions passed for q=5,7,11,17, all blocks of lengths 1–3, target subset {-floor(q/2),0,floor(q/2)}, all two-coordinate wrap cases and joint-coordinate injectivity. Executed equivalent inline Python logic, not the committed bytes; the committed script check_modular_signed_block_residual.py reproduces the loop. No proof-kernel receipt; no general-q proof claimed from the census.

## Cut 3 — canonical hyperfabric wrap/path bridge

**Hyperfabric is primary**; residue, signed mass, discrepancy and norm are readouts, not replacement carriers. Reuse DASHI/Reasoning/TypedHyperfabricCore.agda, DASHI/Combinatorics/TextileFibreHyperfabricExact.agda (indexed-edge trace pattern), canonical FibreRestrictionCore and ProvenanceBearingQuotient. New DASHI/Crypto/ModularWrapHyperfabricExact.agda uses the existing Z5 addition and Block.wrapWitness. Address-indexed join incidence connects child outputs to parent input; edge restrictions commute on the value-labelled ambient incidence family. Each visited join carries its operands and derives the exact signed debit/credit from the existing witness. Generic combineBalance composes local balances for arbitrary charts satisfying the local equality; recursive treeBalance and traceBalance specialize to the actual Z5 trace, summing only visited edges. Ordered leaf readback and arbitrary deterministic leaf-consumer preservation are source-written. Actual Error2/candidateResidual enters the same trace; modular projection plus trace reopens it through the canonical provenance quotient. Equal modular roots with different traces are a negative control. No parallel generic trace core. The full trace retains input data; it does not discover unknown coordinates, prove arbitrary trace validity or certify compression. General odd-q local witness construction, module/ring embedding, trace compression with explicit cost, and exact-head kernel acceptance remain open. P2/D4 and P4/D6 advanced together; P7 pending. Preserve the existing RH/Paper 9 and hyperfabric donor attribution.

Independent arithmetic execution for Cut 3: 26,848 explicit triple-level assertions over all centered triples for q=5,7,11,17 passed; 2,224 triples exhibit differing ordered carry sequences under the two bracketings despite equal total carry and modular root. Join helper also asserts local signed identities. Equivalent inline logic executed, not committed script bytes; reproduce using scripts/check_modular_wrap_path.py. The older 127,352 assertion census was independently rerun with matching count. The ambient fabric labels vertices by address AND residue; this is not a validator of arbitrary externally supplied traces. The total quotient reopen function has a fallback outside generated traces; the theorem covers generated receipts, not arbitrary inputs. The source review also made positive-wrap associativity and leaf balance explicit. No Agda kernel or CI executed.
