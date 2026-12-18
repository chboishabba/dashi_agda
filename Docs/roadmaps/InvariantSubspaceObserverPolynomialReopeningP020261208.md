# Invariant subspace / observer polynomial reopening P0 — 2026-12-08

## Authority and scope
External donor: Claude (Anthropic), *A counterexample to the invariant subspace problem on l²*, released 2026-12-02, https://github.com/anthropics/formal-math/tree/6bb031d7/isp-hilbert-spaces (Apache-2.0; preserve attribution). Independent replay report: https://gocheckyourself.org/open-problems/invariant-subspace/. External formal result is not a DASHI kernel receipt. No CI or native GPU run performed. Master search was selective, not a complete open-PR audit.

Existing donors: DASHI.Analysis.FiniteOperatorReductionCore; DASHI.Core.ReopenableConsumerInterventionCrossDomainRegression (canonical hot/cold reopen crosswalk); DASHI.Moonshine.Monster3BFiniteSchrodingerPointProjectorExact, Monster3BFiniteSchrodingerDeltaExtractionExact, Monster3BFiniteStoneVonNeumannFrontierExact, Monster3BInvariantRestrictionLeanReceiptExact. Do not infer single-generator cyclicity from multi-generator irreducibility.

## Exact receiver
DASHI.Analysis.InvariantSubspacePolynomialReopeningExact: one generator, closure under zero/identity/addition/scaling/T; preservation induction; separating polynomial contradicts a nonzero annihilator of an invariant carrier; idempotent fixed-point criterion. Source-written, Agda acceptance OPEN. Scalar/module laws and Hilbert closedness are not smuggled into the carrier.

For Hilbert orthogonal projection P, invariance iff (I-P)TP=0. For strongly convergent T_n -> T and orthogonal P_n -> P, uniform boundedness implies (I-P_n)T_nP_n -> (I-P)TP strongly. If residuals tend strongly to zero, limit invariant. Fixed x,y with lower bounds ||P_n x||, ||(I-P_n)y|| >= delta>0 prevent collapse. Rank-one P_n onto e_n converges strongly to zero; approximate invariance without persistence is insufficient.

For contractions T,S, polynomial q(z)=sum a_k z^k:
||q(T)-q(S)|| <= sum k|a_k| ||T-S|| by telescoping powers. Unit-ball vectors x,y,x_n,y_n: a finite real pairing margin mu survives if mu > L(q)||T-S||+||q(S)||(||x-x_n||+||y-y_n||). Pairwise separation for every nonzero x,y implies all nonzero vectors cyclic by closed span and orthogonal complement. These are mathematical derivations, not compiled Lean results.

## General observer frame weld
Let V_i J=I with J isometric, weights w_i>0 sum 1, and sum w_i V_i*V_i <= I. For v=Ja+e, sum w_i ||V_i v-a||² <= ||e||². For paired v,w with errors e,f, the total weight of fibres with either error above r is <= (||e||²+||f||²)/r² (Markov + union bound). If good fibres admit norm-one polynomial operators with real pairing >= mu, use zero on other fibres. The lifted operation C=sum w_i V_i* A_i V_i has norm <=1 (Cauchy-Schwarz); pairing >= mu(1-(||e||²+||f||²)/r²). It is not automatically a polynomial of the global generator. Actual split approximation and transport error must be paid on the SAME operator tower. Composition preserves the frame bound by induction. Binary endpoint frame is a special case. A ternary or E8 frame alone does not establish split, Reach, or universal cyclicity.

## Finite controls
Executed using exact integer/rational arithmetic in the available container: all 81 2x2 matrices over {-1,0,1} against 12 idempotents in same grid (972 cases), residual zero iff PTP=TP; checked fixed points from 9 grid vectors. 30 shrinking rational couplings retain nonzero leakage. X=[[0,1],[1,0]], Z=diag(1,-1): x=(1,1) remains in its line under X, Z maps it to independent (1,-1). These are finite controls only. No Agda/Lean/Rust toolchain in execution container.

## Max-cut
- P0.1 algebraic receiver source-written; kernel replay pending.
- P0.2 Hilbert projection and cyclic duality Lean owners: mathematical proofs written above; native source/acceptance open.
- P0.3 strong-limit persistence and nondegeneracy: mathematical proof written; Lean owner open.
- P0.4 weighted observer frame and pair-mass lower bound: mathematical proof written; Lean owner open.
- P0.5 native external donor import/pin verification and exact Reach/Split bridge, including polynomial coefficient bounds and deviations: open.
- P0.6 same-object canonical hot/cold receiver adapter (not just a named donor): open.
- P0.7 ternary/E8 actual single-generator tower multiplier, reach, split: open; no assertion of equivalence.
- P0.8 native Rust finite Krylov/conditioning and certificate replay: open, locate appropriate SLR owner before coding. No product Python path.
- P0.9 independent local Lean/Agda and Rust acceptance: open; no CI.

## Portfolio pass 22 companion — canonical consumer and returning memory

Native source df60d2be uses actual SingleOperator polynomial syntax plus canonical ReopenableConsumerInterventionKernelExact.Intertwiner; a linear map intertwining one generator intertwines all polynomials, converse from degree one, and supplies actual ConsumerDescent. For orthogonal P and contraction T, projected power error <= binom(k,2)||QTP||||PTQ||; exact memory K_j=C D^j B. All retained powers agree iff memory vanishes; finite h residual test j<h by Cayley-Hamilton, and rank of block Hankel is exact minimal linear returning-memory dimension. These classical operator and realization identities have a written mathematical proof, with 756 exact finite power and 766 overlapping finite memory/rank controls, not native analytic proof or external ISP replay. Infinite Reach/Split, persistence, coefficient and physical source budgets remain separate. [Proof and receipts](https://github.com/chboishabba/dashi_agda/blob/98a076b2517dec4c4e876ad32ac878ad6f9df1b7/Docs/proofs/PortfolioResidualReturnMemory20261208.md).
