# TG171 — sharp basin of the existing fractional-volume ascent

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry [PR #1589](https://github.com/chboishabba/dashi_agda/pull/1589) 822e9dbbd79ed037f8a12740175ad112dbc6d0ff. Reuse the existing [fractional ascent and signed v4.W3–W6 flow](YMClayTerminalPeriodicThermalMarkWeld20261207.md), [TG170 GD6–7](YMClayP408TerminalGaussianDeficit20261214.md), [TG143 TB3](YMClayP408TerminalBandCut20261214.md) and the same-H P.408 receiver. No new compulsory producer. The comparison inequality below is Bhattacharjee, Bhattacharya, Lockwood, Romanov, Sessford and Roy, *Proof of the Yang–Mills Mass Gap from a Finite-Volume Bound*, v4 (8 December 2026), DOI 10.20944/preprints202611.1282.v4, Corollary 7 as recorded from the uploaded source in the existing 8 December thermal owner. The public abstract was rechecked on 14 December and still explicitly leaves the weak-coupling inequality open; a fresh complete PDF proof audit was not possible in this round. Preserve Wilson/Lüscher/Bałaban and original JMD, reviewer, donor and meta-introspector attribution. The sharp scalar basin, exact integer iteration and corrected initial reference budget are DASHI deductions conditional on that already selected comparison and its actual source applicability.

**Scope.** Finish the scalar contraction question for the existing optional finite-volume route. This relaxes its initial datum by a proved finite enlargement, but does not prove the initial Wilson inequality, the nonperturbative correction, the marked TB3 floor or B2/L5. The raw final threshold in TG170 is not a necessary threshold at the initial scale.

![Sharp contraction boundary and physical-scale tradeoff](figures/YMSharpFractionalAscent.svg)

## FA1. Use the already admitted comparison without changing the coupling

Keep the original spatial cube of side 2T and time T, at fixed bare coupling. Write

    D(T)=Tr[(K/lambda_0)^T]-1,
    delta(T)=1-Z_(2T)/Z_T²,
    Psi(T)=-log(1-delta(T)).

Here D is total vacuum-normalized excited thermal weight (not the marked BC5 norm also named D elsewhere). The inherited v4 Corollary 7 on the matched cube, for integer T'>=T>=3, is

    D(T') <= F_k(D(T)),
    F_k(d)=((1+d)^((2k-1)^3)-1)^k,   k=T'/T.             (FA1)

This is exactly the comparison used on 8 December to get delta<=1/256 from a 45-fold enlargement, not a new RG extrapolation. Keep the source hypotheses and limits of that application. The same actual bare coupling is used throughout the finite enlargement. Scalar calculations cannot prove the comparison on a different transfer or replace the weak-coupling initial datum.

## FA2. Exact sharp contraction basin

For d>0 set z=log(1+d), A=(2k-1)^3 and l(k)=log F_k(d)=k log(exp(Az)-1). At k=1, l(1)=log d, and

    l'(1)=g(d)=log d+6(1+d)log(1+d)/d.

For k>=1 differentiation gives

    l''(k)=z/(1-exp(-Az)) [
       2 A'+k A''-k (A')² z/(exp(Az)-1)].

Since z/(exp(Az)-1)<1/A, the bracket is strictly greater than

    2 A'+k A''-k (A')²/A
      =12(2k-1)²+24k(2k-1)-36k(2k-1)
      =12(2k-1)(k-1)>=0.

Thus l is strictly convex, including at k=1. No numerical search over k is needed. Moreover

    g'(d)=1/d+6(d-log(1+d))/d²>0.

As d decreases to zero, g(d) tends to minus infinity; g(1)>0. There is a unique d_* in (0,1) with g(d_*)=0. For 0<d<d_* there exists a sufficiently small positive k-1 with F_k(d)<d. For d>=d_* no k>1 has F_k(d)<d (strict convexity even excludes equality at d=d_*). This is the exact basin of *this comparison*, not a necessary condition on the actual Wilson transfer.

For any fixed d0<d_* choose a closed rational interval of k>1 sufficiently close to one with log(F_k(d0)/d0)<=-c for some c>0. For d in (0,d0], convexity of (1+d)^A-1 in d and its zero value at d=0 imply

    F_k(d) <= F_k(d0) (d/d0)^k
           <= d0 exp(-c) (d/d0)^k.                    (FA2)

Writing u=log(d0/d), the certified bound after one step is u_new>=k_min u+c. If d=0 the comparison preserves zero and no logarithm is required. For any fixed finite target d1>0 this gives a finite number of steps and a finite enlargement independent of the mesh. On a fixed positive initial physical clock, rounding an integer (or even integer) T' to a chosen factor inside the interval eventually keeps every step admitted. The actual transfer may of course decrease even when the upper comparison cannot prove contraction; do not use the sharpness statement as evidence for failure of B2.

The rational checker proves

    0.002460537 < d_* < 0.002460538.                      (FA3)

The proof is by the signs of g at those rational endpoints. The logarithm is evaluated after binary range reduction using the positive atanh series and a geometric tail enclosure, not a floating-point root solver.

## FA3. Largest defect-only basin implied by FA1

With actual normalized eigenweights p_i at period T, p_0=1/(1+D) is a largest weight. Independently of vacuum simplicity,

    1-delta=sum_i p_i² <= p_0,
    delta>=2p_0(1-p_0)=2D/(1+D)².

If delta<1/2 then D<1, and the function 2d/(1+d)^2 is strictly increasing on [0,1]. It follows that any strict initial bound delta<=delta0<delta_*:=2d_* /(1+d_*)² guarantees D<d_*, with a uniform strict reserve. Conversely a two-level positive spectrum with vacuum weight 1/(1+d) and one excited weight d/(1+d) saturates this inequality. Thus the defect-only basin deduced using just the positive spectral weights and FA1 is sharp in that precise sense. It is not a statement about the actual set of Wilson spectra. The certified bracket is

    0.004896946 < delta_* < 0.004896951.                   (FA4)

## FA4. Explicit rational rounded iteration, preserving even periods

For a concrete certificate take

    delta0=1/207,  d0=1/410,
    k_min=41/40,  k_max=513/500,  c=3/20000.

Since delta0/(1-delta0)<1 and delta0<2d0/(1+d0)^2, the original condition delta<=delta0 gives D<d0. For every even T>=2000 set T'=2 ceil(41 T/80). Then k_min<=T'/T<=k_max, and T' is even. Exact rational log and exp enclosures verify

    log(F_(k_min)(d0)/d0)<-c,
    log(F_(k_max)(d0)/d0)<-c.

Convexity in FA2 proves the same bound throughout the closed interval, including rounding. The exponential enclosure uses the positive Taylor sum and a geometric upper tail; all inputs are rounded outward as rationals. By the elementary recurrence from FA2, after m steps

    u_m >= c (k_min^m-1)/(k_min-1).

At m=252 exact integer comparisons give u_m>3, k_max^m<645 and exp(3)>20, hence

    D(T_252) < d0/20 < 1/8192,
    T_252 < 645 T_0.                                    (FA5)

If D vanishes sooner the comparison leaves it zero. The final bound implies the earlier final pressure threshold since Psi=2log(1+D)-log(1+sum_i q_i²)<=2D, where q_i are the excited weights relative to the vacuum (q_i in [0,1]). Therefore the existing downstream theorem may be consumed on its actual source and clock scope on this enlarged datum. We do not import a new gap constant, or assert that the enlarged datum meets source applicability without verification. The enlargement factor is deliberately conservative and is worse than the prior 45-fold certificate at its stronger starting condition. Keep the earlier certificate for that case. For the sole scalar basin question, FA2 is already sharp; more optimization of the enlargement factor cannot supply the missing physical interaction.

## FA5. Correct the required signed payment at the initial datum

The existing 8 December thermal owner already distinguishes the raw final pressure threshold 1/4097 from the relaxed *initial* defect 1/256. TG170 GD7's signed reference correction of more than 1.19075 is for reaching the raw threshold on the same datum, not a necessary threshold at the initial scale of this optional ascent. In particular FA4 permits Psi<=log(207/206) at the initial scale. Using the original TG170 reference enclosure 1.1910037<Psi_s(infty), the required signed correction if this sufficient initial bound is achieved is

    liminf(R_(2T)-2R_T)
       >= 1.1910037-log(207/206)>1.18616.                (FA6)

This is only a required amount conditional on satisfying the initial bound. There is no new lower bound on the actual signed Wilson correction. The unchanged Gaussian reference is still far outside even the sharp basin. Period-linear pressure normalization cannot supply FA6.

The exact same-source additive flow W6 is available with the larger strip delta in [1/414,1/207] instead of [1/512,1/256]. The signed normalized covariance integrated along any last-half to first-full crossing must supply 1/414 plus the existing o(1) regularization error. The previous arbitrary-exterior bad-cube estimate remains applicable at its admitted scope. This does not prove that the regular signed covariance is smaller than that value. No uniform normalized-odd moment at vanishing defect is assumed. Direct P.408 remains primary, and is not required to satisfy any of these optional purity conditions.

**Terminal status:** scalar continuation basin supplied analytically at the inherited comparison scope. Actual Wilson initial defect or signed nonlinear correction remains open, as does marked B2/L5. No further scalar continuation task is compulsory; the missing mathematical step is the genuine nonperturbative interaction on the original law. A0.1, A0.2/C1, same-H conditional B1/B3, G1, H04–06 and V01–04 remain as in TG141 OG5. Preserve all 60 historical rows and both false flags.

## Verification

[Python/SymPy checker](../../scripts/check_ym_sharp_fractional_ascent.py) locally executed with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s: 10,271 exact rational/symbolic assertions PASS. Executed Git blob c57a1588790ca981efa2448a72c5308d5e5e4042. Includes exact derivative algebra, rigorous log/exp endpoints, root bracket, finite even rounding controls, recurrence and scale budget. The analytic rounding and recurrence arguments are for all admitted even T>=2000, not merely the finite fixtures. [Rendered and inspected figure](figures/YMSharpFractionalAscent.svg), blob 0f241fb5d40ff4bd231e29de9b2be3dca0612f5c. [Lean](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean) and [Agda](../../DASHI/Physics/YMCollectiveColumnWeld.agda) extend the existing scalar owners with the algebraic factorization and recurrence. Not a continuous Wilson integration, independent external-source acceptance or formal kernel replay. No CI, subagents or master mutation. Parents: [Paper 3](../papers/live/Paper3YangMillsClayDraft.md), [roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg171--sharp-fractional-ascent-basin), [remaining ledger](../roadmaps/YMClayTerminalRemainingLemmaLedger20261204.md).
