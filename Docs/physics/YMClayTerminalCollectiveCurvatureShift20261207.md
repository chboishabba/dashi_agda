# P.46 — finite collective curvature-action transport and corrected mark derivative

7 December 2026. Johl Brown / DASHI research direction and source-specific synthesis, assisted derivation; separate JMD, meta-introspector and original donor provenance preserved. Original Wilson, Lüscher, Bałaban, Creutz/Kennedy–Pendleton and classical Haar, Laplace, independent centered sums, likelihood and total variation comparisons credited separately. No priority claim for these classical methods. The new source-specific weld is finite-shift transport of the actual one-colour action error and a growing deterministic coefficient derivative bound on the smooth corrected exterior mark. Entry #1557 7a90f56c2c861c6c0a5dbb405a6bed6e50305292; #1536 a6c7d9b1, #1444 ae7fc107, #1567 923cc8f9, #1579 b49ec386, #1582 48a0fe14, #1559 75f7d3f6 metadata checked. Recovered all three P.45 owners: OneColourCurvatureAction (P.185–189), GeneratedStapleResponse D1–D4 and RelativeStapleHodge A–E, and actual P.44 Laplace companion. No duplication of their novelty; targeted audit rather than exhaustive master replay. Tranche labels P.45/P.46 are distinct from original terminal spectral equation P.45.

## P.190 — all fixed Lp normalized directional action errors

Use the exact original one-colour retained probability mu_R, original actual generated action A_R and geometric action A_K of P.185 and D1. Write Delta=A_R-A_K, ignoring additive constants. Retain all original retained-only rows and generated factors. Original admitted sparse-action moments and the faithful unitary representation on each fixed connected compact simple G remain hypotheses; no new actor.

The local estimates of P.187/D1 imply for every fixed p>=2

    ||grad(F_e-K_e)||_(Lp(mu_R; local product tangent)) <= C_(G,p)/beta.

Indeed the good-chart bound is C beta^-1(1+K_e^(3/2)); original bounded moments of K_e<=X_e pay every fixed power. On the bad chart use the original polynomial derivative cap and exponentially small probability (no derivative of the indicator). Finite stencil dimension and bounded incidence suffice. At each original tail x, the entire left-frame gradient of Delta has at most four link components; summing boundedly many local gradients gives ||G_x||_p<=C_p/beta. Each G_x is a tuple in copies of the simple adjoint representation. Under the actual independent site gauge h it transforms as Ad_(h_x) G_x; the actual law is invariant under this action. For deterministic direction k let k_x be its tuple at the tail. Insert independent normalized Haar gauges at every vertex into the integral. At fixed q the real random variables Y_x=<k_x,Ad_(h_x)G_x(q)> are independent, centered (simple adjoint has no trivial component) and bounded by M_x=||k_x||||G_x(q)||. The elementary centered bounded-variable exponential estimate E_h exp(t Y_x)<=exp(t² M_x²/2) follows by bounding the exponential by its chord on [-M_x,M_x] and using cosh u<=exp(u²/2). Multiplication and integration of the resulting Gaussian tail gives E_h |sum Y_x|^p <= C_p (sum M_x²)^(p/2). Minkowski in L^(p/2)(mu_R) then gives

    ||D_k Delta||_p <= C_(G,p) beta^-1 ||k||_2.           (190.1)

This extends P.187's L² to each fixed Lp without a number-of-links factor. No independence of the retained cycle field asserted: the independent variables used in the proof are auxiliary Haar gauge transformations, not the physical curvature. No state-dependent k, nor uniform supremum over k(q), is controlled by (190.1). The expected absolute second derivative estimate of P.187 and D1 remains canonical.

## P.191 — actual finite normalized Haar shift, both source orientations

Let T_t be original normalized left shifts exp(beta^-1/2 t k_e) on retained links, with deterministic k. T_t is a Haar-preserving one-parameter transformation; use the original Wilson likelihood and marginal P.119/P.31/P.175 (no approximate Gibbs law). Its normalized density at q is r_t(q)=exp(A_R(q)-A_R(T_t q))=E[R_t|R=q] and E r_t=1. For p>=1 or p<=0,

    E r_t^p <= exp(12 p(p-1) t² ||k||²).

The distribution of T_s q under mu_R has density r_(-s) with respect to mu_R. Thus by Hölder and (190.1) at 2p,

    ||(D_k Delta) o T_s||_p
       <= ||D_k Delta||_(2p) (E r_(-s)^2)^(1/(2p))
       <= C_p beta^-1 ||k|| exp(12 s²||k||²/p).

Integrate the literal smooth action derivative along the shift, and apply Minkowski, to obtain

    ||Delta(T_t q)-Delta(q)||_p
      <= C_p beta^-1 |t| ||k|| exp(12 t²||k||²/p).        (191.1)

The same difference in the shifted law has the same bound, by applying the statement to the inverse shift and changing variables. This is a finite collective response estimate on the actual retained law with arbitrary deterministic support and bounded normalized displacement |t|||k||. It is not a uniform estimate under arbitrary independent replacement of a physical block. No estimate for the absolute value of the total action difference Delta, which may be extensive, is required. The score sign remains that of the original normalized Haar source.

## P.192 — controlled finite geometric likelihood without an unjustified exponential moment

Define the geometric shift ratio rhat=exp(A_K(q)-A_K(T_t q)). Exactly log(rhat/r_t)=Delta(T_t q)-Delta(q)=d_t. Fix a finite normalized displacement bound |t|||k||<=D0. Equation (191.1) gives ||d_t||_p<=C_(p,D0)/beta for any fixed p. But this does not prove E exp(|d_t|) bounded; do not use the unclipped geometric likelihood as a normalized approximation on the whole physical volume.

Instead set b=min(beta,rhat) for beta>=1. On |d_t|<=1, |rhat-r_t|<=e r_t |d_t|, and clipping yields

    |b-r_t| <= e r_t |d_t|+(r_t-beta)_+.

The expected first term is O(beta^-1) by Cauchy–Schwarz and the original second likelihood moment. The expected tail is <= E r_t² / beta. On |d_t|>1, use |b-r_t|<=beta+r_t, P(|d_t|>1)<=C beta^-4, and CS for the r_t term. This proves the actual finite collective estimate

    E |b-r_t| <= C_D0 beta^-1.                            (192.1)

Let bnorm=b/E b (positive at every finite cutoff). Since |E b-1|<=E|b-r_t|, the L1 difference after normalization is at most twice the error in (192.1). Thus the actual shifted probability and the clipped normalized geometric likelihood on the SAME original retained base law have TV <= C_D0/beta. In particular bounded observable response errors are controlled by 2||f||_infty C_D0/beta; for calibrated unbounded marks use their actual moments, not that bounded-test estimate.

The same comparison transports conditional shifts. For any fixed exterior readout W (with shift supported in its literal coordinates and other coordinates untouched when interpreting a block response), put s=E[r_t|W], sb=E[b|W]. Let tau(W)=TV of conditional laws with density r_t/s and b/sb relative to original conditional law. Direct normalization, using |s-sb|<=E[|r_t-b||W]|, gives

    s tau(W)<= E[|r_t-b||W],
    E s tau(W)<=C_D0/beta.

Thus the averaged conditional error under the actual shifted exterior distribution is O(beta^-1). Under the original exterior, CS with tau<=1 and E s^-1<=E r_t^-1 (conditional Jensen and original inverse moment) gives E tau<=C_D0 beta^-1/2. No assumption of a factorized surrogate conditional law after clipping. This is a controlled evaluation of finite directional responses, not the pair-angle essential supremum of P.173, not an independent approximate action measure and not a physical gap. In particular the approximate ratio still uses the actual base measure; no autonomy of the geometric law claimed.

## P.193 — corrected exterior-mark derivatives without a volume factor

Use P.44 Laplace companion C1.3 with the actual one-link conditional expectation M_e=E_e X_e and constrained minimum D_e. On its original good relative-staple chart the unique minimum is smooth. To avoid differentiating a nonsmooth minimum at rough exterior define a smooth gauge-invariant local cutoff chi, equal to one on a smaller fixed good chart and zero outside a slightly larger admitted good chart. For example use a smooth cutoff of the sum of relative squared chords with small fixed thresholds. Define the globally smooth corrected mark

    Dtilde_e=K_e+chi(D_e-K_e),
    eps_e=M_e-Dtilde_e-d/2-c_*/beta.

Here d=dim G and c_* is the coherent first thermal coefficient of C1, independent of q. The function agrees with the exact corrected mark on the smaller chart; the difference from exact D_e is bounded by the original polynomial energy cap on an exponentially rare event. Every fixed Lp error remains O(beta^-2), on the admitted moment calendar. Do not assume global differentiability of the exact D_e itself.

We need parameter derivatives of C1's expansion, not just differentiability of the scalar error bound. In the actual centered chart at U_*(A) the potential G_A(z)=Phi(U_*(A)exp z)-min Phi has value and z gradient identically zero at z=0 for all relative parameter arrays A in a compact smaller chart. Therefore each parameter derivative through order two is O(|z|²), uniformly, and its Taylor remainder in z is bounded uniformly together with those parameter derivatives (smooth compact carrier, implicit minimum). After z=beta^-1/2 y, parameter differentiation of exp(-beta G_A) inserts at most fixed polynomials in y under the same uniform Gaussian domination. For the numerator beta G_A exp(-beta G_A) the same holds including derivative of beta G_A. Taylor-expand numerator and denominator through order three in beta^-1/2, including each derivative through order two in A; odd powers integrate to zero by parity, uniformly for the differentiated coefficients. Justification of remainder: on |y|<=beta^(1/24) all higher-order Taylor products and their parameter derivatives bounded by beta^-2 times a fixed polynomial times a uniform Gaussian, exactly as in C1 and P.187; outside that region use the uniform quadratic lower bound and exterior separation (polynomial beta derivative costs are absorbed). The leading positive denominator stays bounded below and its derivatives bounded. Thus the same ratio calculation as C1 gives

    M_e-D_e = d/2+beta^-1 c_1(A)+O_(C²(A))(beta^-2).

This states a parameter-differentiated uniform asymptotic expansion on the admitted fixed local chart; no independent verification of the analytic proof claimed. Invariance of c_1 under simultaneous adjoint and simple adjoint implies dc_1(0)=0, ||dc_1(A)||<=C r, ||d²c_1||<=C, with r=max_i||A_i||. The relative logarithm of an actual finite exterior path has normalized derivative O(beta^-1/2), second O(beta^-1) in original exterior local unit directions. Using r²<=C K_e/beta yields on the smaller good chart

    ||grad eps_e|| <= C beta^-2(1+sqrt(K_e)),
    ||Hess eps_e|| <= C beta^-2.

Use original moment on the rare complement, where differentiating the true positive integral for M_e gives only polynomial beta caps (bounded X_e, its first two derivatives and finite conditional covariances/cumulants of original scores); smooth cutoff derivatives and the admitted local minimum chart provide polynomial beta caps for Dtilde. These imply for every fixed finite p>=2, uniformly in volume,

    ||eps_e||_p + ||grad eps_e||_p + ||Hess eps_e||_p <= C_p beta^-2.   (193.1)

All gradients and Hessians use original normalized bi-invariant product metric; second derivatives interpreted covariantly, not an arbitrary singular quotient chart. For deterministic coefficients alpha_e, each local exterior stencil overlaps boundedly many other stencils at any coordinate. Pointwise finite overlap CS and Minkowski therefore give

    ||grad E_alpha||_(Lp(product tangent)) <= C_p beta^-2 ||alpha||_2,
    E_alpha=sum_e alpha_e eps_e.

This is a collective derivative budget, NOT a bound on the variance of the scalar sum. A more directional bound follows by the same site Haar averaging as P.190: each tail gradient of E_alpha has Lp norm <=C_p beta^-2 max |alpha| by bounded stencil incidence. Hence

    ||D_k E_alpha||_p <= C_p beta^-2 ||alpha||_infty ||k||_2.

The finite shift argument P.191 transports this to

    ||E_alpha(T_t q)-E_alpha(q)||_p
       <= C_p beta^-2 ||alpha||_infty |t| ||k||
                                 exp(12 t²||k||²/p).        (193.2)

This controls the signed finite directional response of the growing-support corrected exterior-mark error, without replacing an l1 scalar error by an unjustified global l2 scalar fluctuation. The result is on the original law or any original literal retained marginal containing all exterior stencils in the sum, with the same conditional one-link source and exact normalized shift. A deterministic finite displacement in normalized microscopic coordinates need not implement a full physical block motion. Arbitrary gauge-adaptive directions, growing normalized source displacement, absolute spatial connected rows and actual selected continuum mark calibration remain unproved. The P.45 Hodge companion's separate conditional-contact l2 estimate and exact marked-kernel quotient remain canonical.

## P.194 — remaining physical maximum cut and acceptance

P.185–189 exact one-colour action and P45GeneratedStapleResponse, P45RelativeStapleHodge canonical retained. P.190–192 pay fixed-order collective force moments and actual bounded finite-shift likelihood transport including conditional block responses; P.193 pays actual smooth corrected-mark collective derivative cost and finite directional response. Neither estimates the full covariance of the surviving joint relative cycles nor yields a strict physical infrared margin. No independent geometric law or repeated bare-colour approximation asserted. Need scale-calibrated noncontact joint-cycle dynamics including retained-only terms, original generated factors and winding/neutral modes, or direct original normalized periodic terminal P.45 with actual common dense marks. Stationary/periodic order correspondence only if that route is used. Both Clay flags false; reviewed A/C scope, native/OPE replay, independent analytical and exact-head formal acceptance distinct.

Replayed existing one-colour checker at entry, 22488 exact assertions PASS, blob 638fd1ee6ca2e6eec1483194d2755e59a924e343. New actual local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_collective_shift.py: 107018 exact assertions PASS; git hash-object 878e0d03d1e560616c33a202556e2382cdb772e5. Finite exact Rademacher site-gauge moment comparator, cyclic overlapping stencils, arbitrary finite nonproduct likelihood and normalized conditional TV inequalities; not continuous Haar or Wilson integration, differentiated Laplace analytic verification, physical mixing, or Agda/Lean kernel replay. No new formal postulates, no CI/master modification/merge.
