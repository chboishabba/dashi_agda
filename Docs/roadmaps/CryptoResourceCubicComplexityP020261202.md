# P0: resource semantics, cubic source, computational models

Scope fixed by the user: freeze structured lattice and generic probability construction. Reuse actual source owners, not another runtime.

## 1. Shor resource semantics

Audit at parent 2c1d0da6bc62dfa48c572da154120283e49028e4: FiniteQuantumRegister eb3207426e683c11c7000252f8921dfd395c65c3, ShorAmplitudeExecutionPrefixExact ae50072e10ed1d95fd02d8cfa897ad5d409c13e3, ShorFiniteVectorExecutionPrefixExact 2bcc202ec2f34c3e5b59df1bde473410d3d0d6e8, canonical machine e377cfb75f871b5c77d6420dc224146eb9a9d0c4, QuantumExecutionFibreAdapterExact e2694328b8455d51ca86a1bbac591b5f3edc03f0, FibreProgramComplexityExact 275abb34923b91c5c1649c4484f7c520bfc015c6, ShorCertifiedInputCostBoundaryExact 759f342761a0aa2989a1f606180b4b9db04325f1, ShorQuantumFactorProducerReceiptExact eacb82a533ae1d6f68fba347f6218e6a3ba10b6c. Targeted default-branch search did not locate elementary circuit trace compiler; no exhaustive absence claim. Current relevant heads #1548 eb9b4c76e767576aedad21f08235c18917f4fe21, #1561 245f1c580717af7a6a2122aef5a270926832af57, #1000 fa92d0229fca57171841014c55914252f841f529, #1006 fc930b20d8449d2c79904891de7670c46dd84f09. Prior master audit Cut35.

The actual prefix owns the reversible oracle and QFT on one register. Its two semantic stages do not imply two gates. The existing Shor certified problem already contains factor/order evidence, and the execution adapter accepts arbitrary cost profiles. New [trace proof](../../DASHI/ComputerScience/ShorPrefixResourceTraceExact.agda) replays supplied labels on actual ReversibleCircuit objects, derives transition count from the same execution path, proves concatenation and whole-state equality to actual prefix. For a fixed independently specified primitive library, supplied exact realizations of the two actual maps compose to an exact realization; no elementary library or circuit compilation asserted here. Endpoint collision (empty vs identity-padded abstract trace) proves resource count cannot be recovered from final state alone.

Remaining: actual elementary gate library and declared unit, independent semantic realization proofs, layout/schedule/measurement law, full execution coverage and physical-model assumptions. No physical resource estimate or operational circuit synthesis. External source: Shor original https://arxiv.org/abs/quant-ph/9508027 and SIAM J Comput 1997 https://doi.org/10.1137/S0097539795293172; original ideal quantum computational model not a physical hardware receipt. Gate counts, depth, memory and physical execution costs are distinct coordinates. No generic classical simulation bound inferred.

## 2. Ternary cubic theorem

Likely attribution newly recovered: reports dated 2026-11-30 and 2026-12-01 identify Lukasz Olejnik's one-page ternary-error announcement with the same headline time bound; https://thedefiant.io/news/security/researcher-claims-classical-attack-on-a-narrow-form-of-lwe and https://www.cryptocompass.com/articles/olejnik-posts-one-page-proof-on-ternary-error-lwe-decoding . Direct linked original https://x.com/lukOlejnik/status/2127375542584230108 returns HTTP 403 in this session. Exact image/version not independently authenticated. Secondary reporting supports likely attribution only, not correctness. Primary binary-error comparator https://arxiv.org/abs/2609.40321v1 (Kothari, Metger, O'Donnell, Shutty, Wu, 2026-09-30) abstract verified; distinct model, not a proof of the ternary claim.

Existing [cubic alphabet](../support/reference/CryptoCubicAlphabetExact.lean) gives pointwise integral-domain equivalence. New [Lean negative control](../support/reference/CryptoResourceModelBoundaryExact.lean) proves equal zero predicates can have different formal polynomial degrees; it neither validates nor refutes the claimed global theorem. Required independent review of authenticated original: precise algebra and field characteristic, hypotheses of cited geometric and rank lemmas, probability model and quantifiers, asymptotic assumptions, proof of every global implication. No new decoder or global rank/complexity theorem supplied. No generalization to standardized schemes.

## 3. Computational model comparison

Reuse actual AlgorithmRelativeRecoveryCostExact bc330923cf93d7f30d892d4f6d809f0df2545a3c, ConsumerIndexedResidualRefinementExact de668f6dfd6348667c962755cbc221af3f98ae9c, QuantumCryptoHistoryIndexedAlgorithmModelExact c78d77b71f7b5183dc042a1a4cfd693189554173. [Acquisition weld](../../DASHI/Crypto/RecoveryCostAcquisitionWeldExact.agda) includes acquisition, verification and output separately in the existing additive recovery cost, proves exact net saving under explicit overhead accounting. Lean iff says inner saving covers overhead precisely when remaining budget suffices; two directional model bounds imply bounds on directional excess. Conditional on common cost units; no equality of classical steps, quantum gates and hardware time, no inferred search/verification equivalence.

| Endpoint | Status | Remaining |
|---|---|---|
| Actual two-stage prefix replay/count | sourceBacked | Agda acceptance |
| Fixed-library trace realization transport | conditional | Actual independently certified elementary implementation |
| Physical model / measurement | leafOpen | Declared authority and measured/derived resource model |
| Cubic attribution | partialPaid | Original image and source authentication |
| Cubic global theorem | leafOpen | Independent mathematical review of original claim |
| Acquisition-cost accounting | sourceBacked | Kernel acceptance and actual costs |
| Cross-model equivalence | leafOpen | Same task/input law and independently justified cost comparison |
| Structured lattice | frozen sourceBacked | Acceptance of existing proof chain, no new construction |

## Verification

[Local exact regression](../../scripts/check_resource_semantics.py) executed 4136 assertions on 121 public toy reversible traces, append/replay, padding collision, additive budget iff and scalar zero predicate. Git blob c55d2e5200896f245e71f5f0cbd347bd6076c216. These are public toy mathematical controls, not Shor or LWE algorithm performance. No CI, no subagents, no kernel execution; proof bodies source-written. No new axioms or sorry. No cryptographic security or acquisition improvement claimed.
