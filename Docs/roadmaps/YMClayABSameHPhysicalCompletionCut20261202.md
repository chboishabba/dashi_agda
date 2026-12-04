# Clay Yang–Mills P0 A/B/OS same-system completion cut — 2026-12-02

**Status:** exact native source algebra extended; actual physical source estimates and literal Clay solution **not established**. This is a reverse-solved implementation roadmap, NOT a formal Clay proof or an assertion that the mass-gap problem is solved. Prior live head at beginning of this cut: `01d1db0ef7019cd9cfc70f22b00207f243f1c260`; current master `57e509d29202b85cbea10964911bd100fa818d81`. Native Agda changes in this cut are source-written pending kernel. No CI.

## 0. Audited exact terminals and recovered producers

Audit directly compared native #1557 with default-branch search, original source PR #1536, analytic #1444 and cross-domain rollup #1551. Current master advance since `ea52a05c` adds only atmospheric/solar-earth inputs, not a YM construction. The accepted local light102 reflection tranche previously reported as `0032cdb21cf4ce30f088c8d5c8659ef1ea828fec` is still not retrievable as a GitHub commit (422); preserve it as reported local acceptance, not a verified remote owner. Reconcile those exact bytes and the native physical branch before the Agda verification cone.

The literal terminal compiler is `YangMillsDirectSourceOSLiteralClayMaxCutExact.literalClaySolution`. Its input `DirectSourceOSLiteralClayInputs Y` has three fields: `H5.LiteralCompactSimpleDirectSourceContinuation Y`, `Local.Goal1CanonicalCSource Y`, and `H6.LiteralDirectSourceSameSystemNontriviality Y source`. **They are not constructed automatically**. Further real same-H donor `YangMillsClayCMP119RealSameOSH3Exact` identifies the selected spectrum with the *same* H2 OS-reconstructed Hamiltonian but still needs literal R281 selected source, positive gap and a faithful spectrum interpretation. Do not replace the real source with the rational `ℚ` application without a scalar correspondence proof.

### Existing literal source owners

| Goal | Reusable exact construction | Actual unfilled evidence |
|---|---|---|
| A physical one-step | `YMClayW1NativePhysicalIntegralWeldExact`, `YMClayNativeEffectiveRefinementCenteredSourceExact`, `YMClayE1NativeCenteredRefinementApplicationExact` | Local signed effective-vs-bare normalized residual majorant and summable physical tail, compatible running coupling/mark subtraction |
| A selected limit | `YMClayE1OriginalDyadicRefinementSourceExact`, `YMClayE1OriginalSUNFiniteCylinderLawsExact`, `YMClayE1D1NativeSelectedCovarianceLimitExact` | Actual continuum limits in physically calibrated scale/volume, projective compatible joint moments and physical nonconstant test family |
| B finite connected | `YMClayNativeEffectiveRefinementCenteredSourceExact.Joint` | All-sector physical exponential connecting estimate on every required centered dense observable, uniformly in volume/cutoff |
| B continuum | `YMClayE1D1NativeSelectedCovarianceLimitExact.nativeWordContinuumCovarianceBelowEnvelope`, real CMP116/119 selected gap source | Same physical time/space calibration, positive rate and complete dense core, actual source envelope and transfer/spectral correspondence |
| H2 OS | `YangMillsClayCMP119DirectPhysicalH2Exact`, `YangMillsClayPinnedCMP119OSReconstructionExact` | Literal `continuumLimit`, `schwingerBelongsToContinuumMeasure`, `acceptedWightmanOrOSAxioms`, locality/covariance/OS4 for the constructed continuum law, Hilbert/semigroup objects |
| H3 same H | `YangMillsClayCMP119RealSameOSH3Exact` | Actual same selected R281 spectrum for *H2's reconstructed Hamiltonian*, strictly positive vacuum-orthogonal spectral separation |
| C | `YangMillsClayGoal1CanonicalCSourceRound437Exact` | Actual renormalized curvature/composites, Ward/stress/OPE, controlled physical OPE remainder on same continuum field family |
| H6 | `YangMillsDirectSourceOSSameSystemH6Exact` | Actual same-family non-Gaussian/interaction witness retained after limits; mass gap alone is not nontriviality |
| H5 all G | `YangMillsDirectSourceOSCompactSimpleH5Exact` | Actual parameterized physical construction for every compact simple gauge group; SU2 test cases are not general |
| Quantum coupling | `BalabanYM4SourceNormalizedCouplingRecurrenceExact` and native one-loop Bloch | Strict infinite-volume low-p momentum coefficient and full interacting history-dependent remainder |

Do not create another `Set` closure or witness-as-placeholder. Reuse these consumers and attach the actual source proof.

## 1. P0 A: reverse from a real native Cauchy proof

Let `K_m` be the literal fine Wilson measure integrated over all native spectator fibres; `W_m` the actual bare coarse Wilson measure with the calibrated running coupling, `Z_f,Z_b>0). On an actual original selected support `S_m`, the signed density is

[
R_m(v)=Z_bK_m(v)-Z_fW_m(v),quad
R_{m,S_m}(s)=int_{E_m}R_m(s,e)de,quad
int R_m=0.
]

For a centered actual transported word `F_m`, `X_m(F)=int R_{m,S_m}(F_m-c_m)`. Existing Agda `iteratedCauchyFromLocalMarginalTail` consumes

[
int_{S_m}|R_{m,S_m}|,|F_m-c_m|
le b_m(F) Z_fZ_b,quad
sup_{nge N}sum_{m=n}^{n+k}b_m(F)	o0.
]

This is a sufficient quantitative target, not proved by exact Haar reindexing. A signed estimate `|X_m(F)|<=b_m Z_fZ_b` is weaker and would also suffice. Avoid global total variation if local exterior cancellation works. The full remaining source proof is a renormalized effective-action subtraction `-log K_m=eta'_m P_m+V_m+R_m^{RG}` with exact normalized marked source and certified local bounds on `R_m^{RG}`, including exceptional collars, moving observable terms and physical scale. The classical Schur coefficient 1 is NOT the quantum step. The native M=2 finite high-momentum exact quantum sign cannot be substituted for `-log K_m`'s complete interacting history. Use the actual physical support ordering and source provenance, not an abstract bound function chosen after the fact.

The physical UV/IR limit must specify `a_m	o0`, appropriate volume `L_m a_m	oinfty`, actual `\beta_m\), field normalization and simultaneous consistency of all finite marked moments. The dyadic algebraic sides `2,4,8,...` alone do not imply that trajectory.

## 2. P0 B: reverse from a positive physical full-spectrum gap

For two disjoint selected original Wilson supports `X,Y`, the **actual interacting** original bare Wilson joint marginal is `J(x,y)`, with `A(x)=\int J(x,y)dy`, `B(y)=\int J(x,y)dx` and `Z=\int J`. Define

[
C(x,y)=Z J(x,y)-A(x)B(y),quad
int_X C(x,y)dx=int_Y C(x,y)dy=0.
]

The new source-written `Joint.connectedTwoSideCentered` and `Joint.nativeCovarianceCenteredBound` prove the algebraic identity

[
Z^2\operatorname{Cov}(F,G)
 =\int C(x,y)(F(x)-c)(G(y)-d)dxdy
]

and its **weighted absolute bound with both independently chosen centres**. This is strictly more useful than charging `|F||G|`, e.g. for bounded observables take midpoint centres to reduce the cost to one quarter of their oscillation product. This bound remains on the actual source density, not a fictitious independent joint law. Independent centering does not imply exponential decay. For B prove, for the actual time/metric and all required dense Wilson tests, a uniform `A_{FG}e^{-m_{phys}d_{phys}(X,Y)}Z^2` upper bound on that integral (or the weaker signed covariance sufficient for spectral proof), with `m_phys>0` independent of cutoff/volume. The good constrained fibre decays, but the law of total covariance leaves surviving coarse modes; full same-source effective-law clustering must be shown. Existing sparse exceptional-contour suppression bounds only the designated spanning bad events, not every good-field connected cumulant or local exceptional contact term.

Attach the resulting real covariance estimate to `YangMillsClayCMP119RealSelectedGapExact` only after proving `PhysicalSpectrumInterpretation` and the dense-core support, and then use `YangMillsClayCMP119RealSameOSH3Exact` to identify the *same* H2 Hamiltonian. Avoid the rational-to-real implicit promotion and the total-limit carrier which declares all scalar sequences convergent. Actual physical energy translation is not automatically integer lattice time.

## 3. P0 H2 continuum OS and literal local QFT

Finite Wilson reflection-positive Gram tests and their selected limits are necessary but do not alone furnish all Wightman/OS axioms. Pay the actual construction in one family:

1. A calibrated compatible family of original normalized finite lattice gauge-invariant Schwinger functions, with joint mixed moments and support-local spectral/regularity estimates. If reports of light102 reflection positivity are reconciled, reuse its native even-torus OS2 computation. Bond reflection, strict positive transfer and all-domain test closure require separate source checks.
2. A genuine `\epsilon\)-`N` convergence and nontrivial family limit (not the legacy `BalabanClayT5PhysicalMeasureGramContinuityExact` total sequence-limit), including UV/IR distributional regularity, Euclidean covariance, reflection positivity and locality; construct nonzero field normalization along the same trajectory.
3. Construct the OS Hilbert quotient by the reflection kernel, establish translations as a positive strongly continuous semigroup, H as its self-adjoint generator, and the full recognized OS/Wightman domain conditions. The existing CMP119 pinned OS constructors consume actual OS proofs and exact source identity, not synthetic positivity sockets. Preserve `C` renormalized local field/OPE and `H6` same-system nontriviality through this quotient.
4. Confirm all compact-simple `G` rather than silently extrapolating SU(2).

Source registration and actual rigorous estimates are the hard part. A finite gauge theory with positive transfer does NOT automatically have a cutoff- and volume-uniform positive physical mass gap.

## 4. Two useful counterchecks for false terminal promotion

**Finite RP/OS2 is not a uniform mass gap.** Consider two-state reversible transfer matrices `T_n = [[(1+r_n)/2,(1-r_n)/2],[(1-r_n)/2,(1+r_n)/2]]`, `r_n\in(0,1)`, `r_n\to1`. All matrices are symmetric positive semidefinite, stochastic and RP-compatible; their eigenvalues are 1 and `r_n`. The discrete transfer gap is `-\log r_n\to0`. If lattice spacing also shrinks, the physical gap is `(-\log r_n)/a_n`; choosing `r_n=e^{-a_n^2}` makes it `a_n\to0`. Thus neither strict finite RP nor finite positivity supplies a positive uniform physical spectral gap.

**Per-stage gauge/Haar reindexing is not summable refinement.** A sequence of normalized positive measures alternating between two different Gibbs weights satisfies each finite normalization and every reindexing identity, yet its selected local expectation need not converge. The actual `R_{m,S}` estimate and summable tail cannot be replaced with exact change of variables or fixed-volume Laplace.

These are counterexamples to mistaken compiler promotion, not no-go results for YM.

## 5. Current cut source implementation and verification

Updated `YMClayNativeEffectiveRefinementCenteredSourceExact.agda` in the existing `Joint` module: independent marginal zero proof, `leftConnectedWeightedZero`, `rightConnectedWeightedZero`, left/right center removal, `connectedTwoSideCentered`, `nativeCovarianceCenteredBound`. These depend on exactly the previously established original source `joint`, `connectedLeftZero`, `connectedRightZero`, finite Haar Fubini, and ordered scalar ring laws. No new postulates or arbitrary physical rate premises. Both support centers are arbitrary genuine scalars; physical localized estimate still open. Source-written awaiting Agda, not a kernel receipt.

`scripts/check_ym_native_double_centering_20261202.py` independent exact Fraction regression executed locally: 64 seeded positive 3×4 joint measures; 2,048 / 2,048 assertions PASS, including both marginal zero directions, covariance identity, arbitrary independent centers, and centered absolute upper bound. Synthetic finite algebra, not SU(N), OS, or a physical rate.

The missing proof obligations should stay one coarse P0 completion cut, not hundreds of extra terminal records. Any claimed solved status needs literal `ClayYangMillsSolution` actually instantiated and kernel-accepted on a real physical construction, with its nontriviality/compact-simple group scope and no hidden total-limit or postulate sources. No such result is presently established.


## 2026-12-04 terminal priority continuation

See [actual Wilson slab, local influence and separated curvature](../physics/YMClayTerminalSlabSameHCurvature20261204.md). This gives the exact original time-slab kernel/trace interpretation, a local row criterion for the full real centered physical transfer spectrum (no global diameter), explicit temporal diagonal error, selected Gram limit with vanishing defects (c0d58102), and a separated curvature comparator with a concrete AF/OPE noncollapse error budget. It replaces neither the actual uniform source estimates nor continuum construction. Retain C local AF/stress/OPE and all-group scope; optional isolated-particle/confinement/stress-charge common-core work not terminal P0. Direct real spectral form avoids impossible exact rational energy coordinates and requires migration of legacy terminal adapters. Both Clay flags false.


## 2026-12-04 — generated action and finite cumulative quantum trajectory

See [actual two-depth generated action and marked closure](../physics/YMClayGeneratedTwoDepthAdjointMarkedClosure20261204.md) and [canonical remaining-lemma ledger](YMClayTerminalRemainingLemmaLedger20261204.md). Actual generated two-depth classical and finite cumulative regular SU2 one-loop evaluated, including both stationary tree corrections, prior quantum transport and local Haar. Final M=2 p=pi cumulative coefficient -102.82506245694519 is a finite diagnostic, not low-momentum or AF. Next controlling P0 is the actual generated mixed-wave low-p coefficient, directed analytic enclosure, all-depth normalized adjoint drift and uniform interacting marked/exceptional contraction on the same source. Actual final physical coarse-law covariance, Perron alternative or direct physical marked decay, ordered Schwinger test convergence and local AF/OPE/Ward/stress/noncollapse remain unpaid. Both flags false; no other programme added.


## 2026-12-04 — whole-system all-depth source and terminal cut

Controlling integrated mathematical proof and implementation: [all-depth orthogonal generated whole cut](../physics/YMClayAllDepthOrthogonalGeneratedWholeCut20261204.md). Full exact inventory remains [60-label terminal ledger](YMClayTerminalRemainingLemmaLedger20261204.md). Source-body reconciliation of master and #1536/#1444/#1544/#1556 is in the integrated proof, retaining existing conditional compilers and corrected small/large extraction; no new endpoint owner. 4e3c8b81 actual depth-parametric classical chart and orthogonal curvature Gram; depth 3/side1 and depth 2/side2 local float64 passes. Harmonic constant-field classical quartic exactly equals M^4/2 sum ||[q_mu,q_nu]||^2 at all finite depths; native rational curvature trace/representation composition bodies 15d4bfbc pending kernel. c9e16cc3 actual depth-parametric outer quantum shell, with all earlier mixed determinant debts. Depth3 constant Cartan outer Gamma2=-5.308956545330517; depth2 alternating reproduces -52.06769537035787 within 1.2e-13. Matched local blobs, no new low-p derivative, no AF sign, no uniform interacting certificate.

Single dependency cut: actual full same-source chart/group/measure/clock; actual generated normalized beta and uniform local nonflat relative Hessian/vertex, corrected extraction/outer reinjection and shared marked norm; physical reference and direct residual angular decay OR same slab transfer/Perron bound; ordered joint renormalized distributional convergence, E(4)/OS and local AF/OPE/stress/Ward/separated noncollapse; real same-H, all-group literal terminal and local acceptance. These are exact outstanding source estimates, not replacement interfaces. Prior Gaussian/projector, finite Haar, source-derivative, exceptional connecting-event, marked compiler and physical spectral receivers retained. The actual physical estimate for the final coarse measure and the uniform interacting local field estimates remain independent of the flat/one-loop work. Next actual implementation: complex external mixed-wave p=0 Taylor transport plus directed analytic enclosure and actual conditional marked localization; do not repeat constant/alternating diagnostics as substitute. No kernel or CI; both Clay flags false.


## 2026-12-04 — actual generated cumulative low-momentum continuation

[Existing whole-cut proof, sections 10–12](../physics/YMClayAllDepthOrthogonalGeneratedWholeCut20261204.md). 2113fee3 lifted nonperiodic external wave evaluator; edd66873 actual second-order external Taylor algebra; 52a8ce2a previous-quantum-action transport on intermediate aliases; 34cfcfb3 exact rational first/two flat inverse strip bounds. Final exact committed script blobs verified, local 90s campaigns passed after fixing the Haar edge scatter and optimizing sign-node parity following an initial Taylor timeout. Final generic depth-two replay and all 16 previous internal alias nodes passed (four checkpointed batches). SU2 final internal grid M=1, L=4, outer p^2=-.9762663087659784; previous transported p^2=.1657628991171572; cumulative p^2=-.8105034096488213. Bare M=1 control .28743489583333337. Actual finite regular low-p evaluator now operational at depth two; numerical alias threshold 1e-11 and one final internal quadrature node, no interval, no normalized all-depth AF sign. Exact Laurent H1 13793 terms, first moment 409/16, strips 1/4908 and 1/15851508793344000, inverse <=96 using existing coercivity; second conservative strip insufficient for useful full loop sign. R02 fixed finite-depth, volume-uniform small nonflat relative Hessian proof written in the same whole-chart whitened geometry with the actual constraint reaction; no depth-uniform radius, full Haar/exceptional activity or strict RG norm. Exact finite-source refinement connected insertion derivative also written; actual summable renormalized distribution defect estimates and physical coarse-law decay remain unpaid.

Keep the five open controlling tasks: infinite-volume adjacent common adjoint marginal and normalization; useful directed full quantum enclosure; depth-uniform interacting regular/outer marked contraction; actual surviving physical coarse-law decay or same-source fixed physical slab estimate; ordered Schwinger convergence and local quantum identification on same H. Do not replace them with finite perturbative checks or published conditional cube result. Both Clay flags false; no kernel run, new postulates or CI.

## 2026-12-04 — joint directed strip and exact external aliases

[Whole-cut proof sections 13–15](../physics/YMClayAllDepthOrthogonalGeneratedWholeCut20261204.md). 225c3379 actual joint-whitened two-depth rational strip 0.000037358 with generated Schur inverse <85.713 (5.92e11 improvement); 95811d8a actual composed regular-loop analytic envelope, valid at two depths but absolute sufficient grid 33554432^4, unusable for a practical sign proof; b118c467 exact external Taylor alias support: 13 of 16 vanish through second order, all 16 inner inverse identities, outer inverse and exact reconstruction pass. 1322172e cumulative checkpoint evaluator with exact alias preparation, source hashes, separate outer/prior node sets and no incomplete cumulative estimate. Exact preparation, incomplete-grid check and M=2 prior node 0 passed locally (prior determinant p^2=-.11510646413513342, prior Haar p^2=.03222656250000005 before factor 16); separate outer M=2 node (1,0,0,0) determinant p^2=2.0341980241659554, Haar .5156250000000013. Full M=2 not run. 2b656a15 proof record. Next complete finite grids with local 90s checkpoints and useful local directed bounds, not the huge absolute-envelope sufficient grid. Common normalized infinite-volume/all-depth marginal, useful directed sign, uniform nonflat interacting contraction, actual surviving physical coarse-law decay, and renormalized ordered Schwinger convergence/local quantum identification remain OPEN. Nov 26 2026 preprint revision still assumes fixed-physical-size pressure and an existing continuum limit. No Agda kernel/CI, new postulate or Clay promotion; both flags false.


## 2026-12-04 — recover #1573 HEPData reflection/consumer geometry as YM method donor

User source correction: the intended recent donor is #1573 at 0b2504ee1eeb7c1ac64830349c3c34ef126c7579, not just the historical CMS t43/t44 contact. Read actual DashifinePolynomialReflectionTransportExact, TrialecticDashifineParityCarryExact, SignedFourierHistoryReopeningExact, KKWilsonCharacterFibreActionExact and TrialecticGoldenNVSelection20261204.md. Original dashifine/main source blobs verified: 26_hepdata_BCD_iterated_contraction_dashi_native_project_to_field_first.py 7db6b5eccaff8cb6e25667533aa7edf5118f7b24 (centered log-x polynomial GLS/WLS, covariance-whitened residual), 26_hepdata_mdl_fejer_closestpoint_signature.py 228c7e2a017817a426a57cecdd58e04ad9aa941c (literal b1/b3 mask, Euclidean closest-point and degenerate masked quadratic tests). #1573 T04 records historical 153/156 exact residual nonincreases, 156/156 within 1e-12, 123/156 full norm nonincreases; not rerun here. The parity owner proves rational split/rejoin, reflection Reynolds average and Euclidean Pythagoras for each even target. The native trit carry owner retains signed multiples of 3 and an exact reflection intertwiner, not a physical map from HEPData coefficients to YM. No fitted beta coordinate is a running gauge coupling. A log-x reflection is not automatically OS time reflection, external momentum reversal, or a physical symmetry of the selected continuum theory.

Use #1077 exact consumer factorization and #1421 Balaban conditional reopening/total covariance together with #1573. The actual proof-producing transfer is as follows:
- For the actual YM external momentum Taylor jet, apply the existing reflection/parity algebra only after identifying the actual reflection of the complete chart, colour, marks and internal integration. Even total traces may contain pairs of odd vertex terms; retain these in the p^2 coefficient, never mask odd jets before multiplication. For a real symmetric reflection involution R, P=(I+R)/2, Q=I-P. If actual quadratic metric M commutes with R, <Px,Qx>_M=0 and ||x-y||_M²=||Px-y||_M²+||Qx||_M² for y=Py. In GLS M=A^T Cov^-1 A this commutation requires proof from the actual sampling/covariance, not the original Euclidean mask. For the YM actual whitened metric use the verified intertwining or retain cross blocks.
- If M>0 but mixed blocks survive, minimize over Q: effective metric M_PP-M_PQ M_QQ^-1 M_QP. This is the existing operator Schur owner, not a new metric. For a true RG derivative J on retained/relative split, bound both off-diagonal couplings, not only QJQ: if a=||PJP||, b=||PJQ||, c=||QJP||, d=||QJQ||, weighted max norm with weight w>0 contracts if a+b w<1 and d+c/w<1. Such w exists for b,c>0 and a,d<1 iff bc<(1-a)(1-d); zero blocks handled by the original inequalities. Apply to irrelevant/marked directions after extracting relevant/marginal transport, not to the marginal running itself. Actual uniform estimates still unpaid; HEPData residual descent alone supplies none of these constants.
- #1573 signed Fourier history reopening is an index-code donor for the exact lifted alias and Galerkin non-descent tests, not a new YM amplitude estimate. Existing exact external alias Taylor support and periodic lift retained. Use actual linear functional on the paired parity blocks for directed trace enclosure; no arbitrary deletion of fibre coordinates.
- #1573 KKWilsonCharacterFibreActionExact and KKWilsonPeriodicCharacterCompositionExact compose same-irrep slab coefficients and retain representation multiplicity; they are useful exact spectral/reopening checks only, not full interacting periodic plaquette integration or a physical same-H gap. Keep original native Wilson physical coarse law and conditional covariance, and the actual remaining coarse term. For ordered Schwinger use joint conditional transport rather than products of projected marks.
- Retain master YMClayCMSDrellYanEmpiricalContactBoundaryExact, CMS W3 and #1077 comparison provenance as downstream QCD diagnostic (chi2/dof 2.1565191176, mean prediction/data .9941233097; frozen criterion only). Compare actual pure-gauge step-scaling/gradient-flow and gauge-invariant glueball/correlation data for physical normalization and independent validation once actual corresponding observables are derived; do not substitute collider fits or finite lattice measurements for universal source estimates. All five P0 obligations retain their prior OPEN/partial status; no kernel, CI, new execution or proof promotion in this audit. The original #1573 source owners are not copied or merged into #1557.


## 2026-12-04 — #1573 actual source implementation: marginal transport, signed loop, coupled feedback

[Integrated whole-cut proof, sections 16–20](../physics/YMClayAllDepthOrthogonalGeneratedWholeCut20261204.md), 1a5232fa. Retain original #1573 Dashifine parity/closest-point donor, #1077 consumer descent, #1421 conditional covariance as METHOD donors, not physical coefficient identification. 995111a6 directed rational local joint Bloch whitening: actual signed Laurent slopes 33.36252 vs 55.86093 at k=0 and 38.00347 vs 61.41762 at k=pi e0; certified local radii .006207692/.005459224 and generated inverse <31.5864/<41.5972, exact integer residuals checked. Not a global torus coverage or full-loop error bound. e8b30710 signed whitened mixed-shell trace with direct shifted H2; complete odd square before absolute values, actual k=0 absolute scalar-term budgets inner 28.88894 ->7.16172, outer 63.33455 ->33.65915; generated outer p^2=-.9762663087659802 replay; exact conditional directed error receiver for upstream vertex bounds. 1a40689b independent exact rational ACTUAL averaged first-shell complete cubic/quartic/Haar external Taylor sign nodes: k=0 total p^2=883/3072, k=pi e0=581971/592704; no full M=2 grid or infinite-volume sign claim.

Critical mathematical weld 3c28f526/a637ea58: actual averaged quotient axial stiffness K_L=w/[1-(1-L^-2)w/6], literal block-average multiplier, and existing actual regular Ward identity prove at each fixed finite depth the two physical axial aliases satisfy high amplitude O(p^3) (<=|p|^3/24 for |p|<=1) and low amplitude q/(1+exp(i p/2))+O(p^4) (defect <=|p|^4/48), uniformly in L for the classical saddle. Transverse-index aliases have zero physical field; the other nonzero gauge-coordinate aliases are longitudinal. Exact L=4 rational jets verify the two noncentral coordinate aliases are pure gauge through order 2; 64 actual path/gradient comparisons, 128 actual depth1/2 quotient alias comparisons, max defect 4.21e-16. For the fixed-depth infinite-volume regular one-loop kernel, Ward gives zero constant and removes longitudinal terms; previous quantum gradient at flat vanishes. Therefore the previous marginal transports with exactly unit factor 16*(1/2)^2*(1/2)^2=1, gamma_j=gamma_(j-1)+gamma_j^outer. This PAYS previous-loop marginal normalization/transport; no need to repeat previous internal integration for the actual infinite-volume axial marginal. Finite grid nonperiodic external Taylor diagnostics still require transport and winding errors; no new cumulative finite-grid number claimed. Remaining common adjoint increment (subtract direct Casimir drift), its directed infinite-volume enclosure, asymptotic drift/sign and uniform higher loop error OPEN.

47b2c3e8 existing BalabanTopDownStrictContractionBudgetExact: exact adjugate weights v=(1-d+b,1-a+c) for nonnegative two-sector derivative cap M, (I-M)v=Delta ones with Delta=(1-a)(1-d)-bc. Necessary/sufficient positive weighted strict row criterion; exact componentwise radius headroom R Delta including zero cross-coupling cases, native source proofs pending kernel. Actual depth-uniform derivative caps a,b,c,d and nonlinear/exceptions injection are OPEN. R08/R09/B or Q physical coarse-law decay still OPEN; E/C actual renormalized ordered distributions, same-H local quantum identification OPEN. No new proof or authority fabricated from collider data, regular perturbative Ward not full nonperturbative marked Ward. Both Clay flags false; no Agda kernel or CI. Proof source written, independent exact and numerical tests separated.
