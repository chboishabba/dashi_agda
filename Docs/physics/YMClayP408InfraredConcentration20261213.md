# TG109 — spatial spectral monotonicity and soft infrared concentration

13 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 59fad89d3592a7fe6a8aafa9c55d79c3b60eb705 (TG108). Reuse original [PF1–5/SV1–3](YMClayP408PerronFlux20261213.md), [P.205–210](YMClayTerminalSignedPlaquetteSusceptibility20261207.md), [actual stationary moments §10.6, §11.1–4](YMClayTerminalAllGroupUniformMarkedUV20261204.md) and [P.265](YMClayTerminalSourceVisibleHodgeLift20261208.md) for the same exact-curl Gaussian reference. Lüscher, Construction of a selfadjoint, strictly positive transfer matrix for Euclidean lattice gauge theories, DOI 10.1007/BF01614090; Wilson, DOI 10.1103/PhysRevD.10.2445; standard finite geometric Fourier sums, Fejer averaging, Wick and spectral calculus. The spatial monotonicity + soft local concentration estimates are DASHI deductions on the admitted original stationary source; inherited UV analytical estimates still require independent scrutiny. No generic phase model of Wilson or prior-art priority claim.

## IC1. Strengthen SV1 to monotonicity, including the actual contact

At a fixed finite original periodic rectangle, take a single real normalized bare spatial plaquette orientation X=beta(s-E s). Fourier transform in all but one spatial direction with complex transverse coefficients, as in SV1. We also allow a finite real temporal average of this mark: its support in the chosen SPATIAL direction still has width w=0 or 1, and reflection about the bounding slices preserves every temporal coefficient. Thus SV1's complex symmetric insertion B in a real eigenbasis of the positive spatial transfer K is unchanged in character, though its entries are different. For stride l=1 or 2, n sites in that axis, all separated positions m=1,...,n-1 give a sum of terms |B_ij|² lambda_i^(lm-w) lambda_j^(l(n-m)-w)/Tr K^(ln). Centered insertion and actual contact c0 are as in SV1.

Pair i,j by symmetry of |B_ij|². For positive eigenvalues and lambda_i<lambda_j each pair is a nonnegative constant times r^m+r^(n-m), r=(lambda_i/lambda_j)^l. The Fourier sum including its artificial m=0 value is exactly

    sum_(m=0)^(n-1) (r^m+r^(n-m)) exp(i k m)
      = (1-r^n)(1-r²)/(1-2r cos(k)+r²)

on the discrete periodic frequencies. Removing the artificial contact changes only the k-independent term. The diagonal and equal-eigenvalue pair contributions give constant sequences in separated m and hence nonnegative multiples of the zero-mode spike plus a constant. Zero eigenvalues follow by taking positive approximants in each finite spectral pair, keeping the actual contact fixed. For infinite spectral lists, first take finite partial sums of the separated terms, retaining the same c0; the separated traces converge by the hypotheses of SV1 (bounded slice multiplication or square-integrable inserted slab kernel). No sum of artificial contact terms is required to converge. Each finite partial sum is separately decreasing on the absolute grid angle in [0,pi]; pass to the limit. This proves for the diagonal structure factor (including the actual contact) that each axis is separately even and decreasing in absolute lattice angle, holding the other angles fixed. Take the original infinite-time stationary limit at fixed spatial cutoff as in SV1. In particular C_X(k)<=C_X(0). Applies also to the diagonal spectrum of the temporally averaged mark. Cross-orientation entries need not be individually monotone, but the trace is. The matrix is PSD as a covariance matrix.

## IC2. Actual local block covariance

Use g=beta^(-1/2), integer R tending to infinity with g R^38<=1, and all spatial sides >C R^7 as in §11 (time length first infinite at fixed cutoff). All blocks below lie inside one admitted radius-R patch; for example each side <=floor(R/4), with a fixed smaller fraction if needed for the root geometry. For any two bare normalized plaquette energies in that patch, §11.4's expansion Y=||F_g||²/2+O_Lp(g²) and §11.3's degree 2 and 4 comparison imply that their centered covariance differs from the corresponding infinite-lattice Gaussian curvature-energy covariance by at most C_G R^-2. This uses arbitrary positions in the patch from (11.4), not an extension of the relative separated temporal asymptotic to all distances. All group and normalized trace constants absorbed in C_G.

In the comparator, the color covariance is the orthogonal exact-curl projection on lattice two-forms, independently per Lie algebra color. For a fixed orientation and site, write its curvature block X_x and the Gaussian covariance blocks K_xy. Wick gives Cov(||X_x||²/2,||X_y||²/2)=||K_xy||_HS²/2. The sum over y in any subset is bounded by half the trace of (K²)_xx, hence a uniform constant since K is an orthogonal projection (or a restriction thereof). This includes time and space. The Schur bound and actual per-entry error therefore give for any deterministic weights alpha within the patch

    Var(sum alpha_x X_x) <= C_G (||alpha||²_2 + R^-2 ||alpha||²_1).     (IC1)

Here X_x on the left is the actual centered normalized scalar plaquette mark. In particular the uniform average over a rectangular block of V_B=m*ell_1*ell_2*ell_3 sites has variance <= C_G(V_B^-1+R^-2). No independent fields or actual Gaussian replacement.

## IC3. Soft energy localization at a fixed spatial momentum

Use unitary spatial Fourier transform, N=prod n_i, original stationary T=e^(-a H_a) on centered functions (H_a defined by spectral calculus on positive eigenvalues, lambda=0 counted as infinite energy). For a normalized single-orientation spatial Fourier mark X_k, put C_soft(k;E)=||1_[0,E](H_a) X_k||². For its literal Euclidean temporal average over m consecutive slices, the variance at momentum k is

    C_m(k)=<X_k,q_m(T) X_k>, q_m(lambda)=m^-2 sum_(s,t=0)^(m-1) lambda^|s-t|.

For 0<=lambda<=1, q_m>=lambda^(m-1), so C_soft(k;E)<=exp(a E(m-1)) C_m(k). It is C_m, the full variance of the temporally averaged mark, which is separately monotone by IC1; do not assert monotonicity of the spectral cutoff C_soft itself.

Let D_ell(k)=ell^-1 sum_(s=0)^(ell-1) exp(i k s). For |k|<=1/ell its real part >=cos(1), and hence its squared magnitude >=cos²(1). Spatial Parseval gives

    Var(block mean) = (1/N) sum_k C_m(k) prod_i |D_(ell_i)(k_i)|².

In particular for the frequency box B_ell={|k_i|<=1/ell_i}:

    (1/N) sum_(k in B_ell) C_soft(k;E)
      <= C_G exp(a E(m-1)) ((m prod ell_i)^-1+R^-2).             (IC2)

For a given k take the subbox |u_i|<=min(|k_i|,1/ell_i), with count L_i=1+2 floor(n_i min(|k_i|,1/ell_i)/(2pi)) in each axis (threshold <=1<pi). Every C_m(u)>=C_m(k) by separate monotonicity. Thus

    C_soft(k;E) <= C_G exp(a E(m-1)) N/prod_i L_i
                         * ((m prod_i ell_i)^-1+R^-2).           (IC3)

Choose m=floor(R/4) and ell_i=max(1,floor(min(R/4,1/t_i))) with t_i=min(|k_i|,1), interpreting 1/0 as infinity. Then 1/ell_i is comparable to max(t_i,R^-1); the actual subbox threshold is t_i; L_i/n_i comparable to q_i=max(t_i,n_i^-1), uniformly including k_i=0. Absorbing fixed constants,

    C_soft(k;E) <= C_G exp(a E R)
       * [ R^-1 prod_i max(t_i,R^-1) + R^-2 ] / prod_i q_i.      (IC4)

This is an actual soft marked upper bound, not a bound on all physical eigenstates or a claim of scale-independent mass.

## IC4. Consequences: shrinking paid region and true remaining concentration

For any fixed 0<eta<2 consider prod_i q_i >= R^(-2+eta). If every q_i>=R^-1 the first numerator term divided by prod q_i is <=R^-1. Otherwise one factor max(t_i,R^-1) is R^-1, and the other factors <=1, so that first term is <=R^-2 before division. Hence IC4 is at most C_G exp(a E R)(R^-1+R^-eta). On logarithmic coupling with R growing as a small power of beta and aR->0, choose E=(aR)^(-1/2) in fixed units. Then aER->0, E->infinity. For a physical clock b a bounded below by a positive constant, spectral splitting gives

    C_X,2b(k) <= C_soft(k;E)+exp(-2baE) C_X(k)

in each orientation, and in matrix order for the joint three-orientation columns. The trace bound controls the PSD soft matrix by at most 3 times the scalar envelope. P.207/SV3 gives C_X(k)>=c_G I on its admitted group/calendar (C_X-C_X,2b>=c_G I, with C_X,2b PSD), so in this larger region

    C_X,2b(k) <= [C'_G(R^-1+R^-eta)+exp(-2baE)] C_X(k)          (IC5)

for all sufficiently small a. Thus the relative squared physical return tends to zero uniformly here, not merely bounded away from one as in SV3's fixed lattice-momentum region. This pays bare marks only. The envelope includes the genuine overlap and orientation cross terms via PSD trace, not a diagonal-only loss assumption.

IC2 with ell_i comparable to R^(1/3), m comparable to R, yields total normalized soft spectral mass O(R^-2) in a spatial cube of angles O(R^-1/3) when aER bounded. At fixed physical k=ap and fixed physical box, q_i=O(a) for bounded p, so IC4 can still cost O(a^-3 R^-2). At exactly zero C_soft<=C_G exp(aER) N/R². This improves the old volume bound but is still much too large. No fixed-smear calibrated spectral upper follows: normalized low-mode vectors can concentrate where the count is tiny, and field renormalization can multiply the small uncalibrated per-site mass. No comparison of stationary and selected periodic order is inferred.

A negative inference control is the sum of a fast spatially white stationary field and an independent spatially constant mode of variance R^-2 with temporal eigenvalue tending to one on the physical clock. The latter adds R^-2 to every site covariance and N R^-2 at zero momentum only. Its spatial transfer positivity and separate monotonicity are compatible with the local covariance error envelope; the fast part can provide a constant absolute microscopic loss. At N/R²->infinity the normalized zero-mode return can tend to one. This is an abstract positive Gaussian covariance/transfer fixture, not a Wilson counterexample. It explains why shrinking the UV error by further logarithmic powers cannot by itself close B2/L5.

## Verification and controlling remaining payment

Local OPENBLAS_NUM_THREADS=1 timeout 90s Python scripts/check_ym_infrared_concentration.py: 97104 exact rational assertions and 51072 numerical controls PASS. Periodic rational kernel monotonicity, positive temporal average multiplier, actual separated exponent inventories including zero/equal eigenvalues and contact freedom, finite complex symmetric insertion and Fejer subbox count. Synthetic transfer/covariance tests, not 4D Wilson simulation or independent validation of inherited estimates. Executed blob 687f9aaf911a59d1f73ed88ab79917664ed5f359. Lean cross-multiplied scalar source appended; no Lean or Agda executable on PATH. No manual CI, master mutation, merge or promotion. Main missing producer remains actual scale-local central covariance / score-enrichment or same-H physical relative loss on fixed-smear words, including zero momentum and complementary sectors. TG108 exceptional-row, growing-wall and retained margin obligations unchanged. Both flags false.

### TG111 — zero-mode retained wall score

[Analytical owner](YMClayP408ZeroWallScore20261213.md). Actual independent-copy zeta conditional square, physical form 0<=A_W<=I-T^(2b), uniform eliminated microscopic soft contact O(aE) for b=1 at every normalized bare momentum including zero, with no N/R² penalty on that component. Exact nested generated wall score and translation-averaged two-sided contact. Concurrent TG110 MC4 extends O(1) contact to width cM; MC6 gives soft O(aE M^(1/2)) to width c floor(M^(17/8)). Retained induced wall score, temporal joint seam, full calibrated fixed-smear words and B2/L5 remain OPEN. No stationary/periodic order identification or new mandatory gate. 14,435 exact controls PASS; Lean scalar source only; both Clay flags false.
