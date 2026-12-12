# P.84 — normalized horizontal likelihood and collective conditional Casimir covariance

8 December 2026. Johl Brown / DASHI, ChatGPT-assisted source-specific synthesis. Original Wilson/Bałaban, classical conditional likelihood ratios, chi-square divergence, cumulants and Hölder credited; distinct JMD/meta-introspector and donor provenance retained. Entry #1557 df534e7f5e0a2976a49e9dda9d36640d8ce2c99e. Actual WholeCut §§36,56–57 and P.81–82 reopened; concurrent P.83 collective horizontal Fisher proof at 9becd3c768cc3571d0a37a793c03cf4e9dc02a65 preserved. No new source law, no global regular cutoff.

## P.372 — collective higher moments of the actual centered horizontal score

At fixed admitted J, write g=beta^-1/2<=1/2 and L=1+log(1/g). Use P.83's actual local normalized horizontal score A_i, including truncated relative inverse and Q-dependent frozen frame, and a_i=A_i-E[A_i|Q]. The local §56.1 bound holds in every fixed finite moment order. For fixed n>=2,p>=1, the near conditional cumulant estimate is
    ||kappa_Q(a_i1,...,a_in)||_p <= C_(J,n,p) g^n
by the finite moment partition formula and conditional Jensen/Hölder at increased fixed orders. For far roots, as in P.83, expand each score in the local original derivative stencils with deterministic exponentially decaying envelopes on the Q-measurable coefficients; conditional cumulants are multilinear over Q-measurable coefficients. Apply the existing §36.3 fixed-J halo bound to the original local derivative products, splitting a longest spanning-tree edge of the local stencil labels as in §56.3. Their crude bounds are polynomial in g^-1. Sum the exponentially weighted lift envelopes before claiming locality; the triangle inequality transfers the diameter estimate to the score roots with a smaller exponential rate. Thus the far bound is C g^-P exp(-c diam(i1,...,in)) for finite P and c>0 depending on J,n,p. This uses the inherited fixed-order halo hypotheses for products, not just the two-score covariance. With the prescribed padded embeddings, split at A_(J,n,p)L large enough for far rooted sum <= C g^n. Four-dimensional root counting gives
    sup_i1 sum_(i2,...,in) ||kappa_Q(a_i1,...,a_in)||_p
        <= C_(J,n,p) g^n L^[4(n-1)].
Every root slot enjoys the bound by symmetry. For finite deterministic coefficients k, use |k_i1 k_i2| <= (|k_i1|²+|k_i2|²)/2, and |k_i|<=||k||_2 on the remaining slots. Thus
    ||kappa_Q(A_k,...,A_k)||_p <= C g^n L^[4(n-1)] ||k||_2^n.
This generalizes P.83's n=2 row, on the same inherited conditional halo assumptions. For the centered sum a_k=A_k-E[A_k|Q], the conditional 2m-th moment is the sum over partitions without singletons of products of conditional cumulants. Hölder and the previous bounds yield
    ||a_k||_(2m) <= C_(J,m) g L^[4-2/m] ||k||_2.
Indeed each partition with b blocks contributes at most C g^(2m) L^[4(2m-b)] ||k||^(2m); b>=1. All fixed p moment orders therefore satisfy ||a_k||_p<=C_(J,p) g L^4 ||k||_2. For a single local direction the original §56.1 bound is O(g), without logarithms. No all-order common constants or arbitrary Q-adaptive k claim.

## P.373 — normalized relative likelihood, not only Hellinger

Restrict k to the compatible deterministic collective direction class of P.83/P.82: its combined flow Phi_t is a product Haar-preserving one-parameter group after disintegration over unchanged tree variables, with a retained flow phi_t and fibre isomorphism psi_t; its normalized Hessian cap is |X²S|<=M<=C_J||k||². Write A_k=XS. The full law is the actual original compact chart density exp(-S). Put
    R_t(x)=exp(S(x)-S(Phi_t x)),
    Z_t(Q)=E[R_t|Q],
    r_t=R_t/Z_t.
Then r_t is exactly the density of the pulled-back target conditional fibre relative to the initial fibre, E[r_t|Q]=1. The actual denominator remains, and its negative moments are controlled. Original Haar IBP yields E exp(lambda A_k)<=exp(M lambda²/2) for either sign; Taylor gives for every real q
    E R_t^q <= exp(M(q²+|q|)t²/2).
For p>=1, Jensen Z_t^(-2p)<=E[R_t^(-2p)|Q] and Hölder imply
    ||r_t||_p <= exp(M(2p+1)t²).
The derivative of the normalized conditional likelihood is exactly
    d_t r_t = -r_t (a_k o Phi_t).
P.82's full-law pushforward L² likelihood bound <=exp(Mt²/2) gives
    ||a_k o Phi_t||_(2p) <= exp(Mt²/(4p)) ||a_k||_(4p).
Use Hölder with ||r_t||_(2p) and integrate from 0. Writing delta_k=g L^4 ||k||_2, obtain
    ||r_t-1||_p <= C_(J,p) delta_k |t| exp(M(4p+1+1/(4p))t²).
For |t|<=T, pointwise sup |r_t-1| <= integral_-T^T |r'_s| ds, so the corresponding Lp bound is <=2 C delta_k T exp(M(4p+1+1/(4p))T²). In particular for each fixed J,p,T and bounded deterministic ||k||, the response is O(g L^4) with no support-cardinality factor; for one local direction use O(g). No Haar-preserving assertion for adaptive V-dependent displacements. The supremum is evaluated on the original law, not the law of an adaptive transformation.

Define chi_Q(t)=E[(r_t-1)²|Q]. Conditional Jensen gives
    ||sup_|t|<=T chi_Q(t)||_p <= ||sup_|t|<=T |r_t-1|||_(2p)^2
        <= C_(J,p,T,||k||) g² L^8 ||k||².
For any square-integrable common fibre test F, including Q-dependent F, exact Cauchy–Schwarz on the initial fibre gives
    |E[r_t F|Q]-E[F|Q]|² <= Var(F|Q) chi_Q(t).
The normalized bound is simultaneous for all tests in the sense of the common pointwise chi-square envelope; no adaptive direction supremum. This is the finite counterpart of P.83's infinitesimal variance-relative result and is stronger than bounded-test TV. A variance-relative physical interpretation still needs a comparison to the actual calibrated physical norm. No claim of pointwise uniform chi-square at every frozen exterior.

![Inspected conditional likelihood diagram](diagrams/YMClayTerminalHorizontalLikelihood20261208.svg)

## P.374 — growing-support original Casimir conditional connected response

Let K_e=beta sum_(p incident e) s_C(U_p) be P.81's original mark, with the actual Casimir matrix even in reducible representations. It is fixed-stencil smooth quadratic-leading and fits the §56.3 mark class. For deterministic finite signed coefficients alpha let F_alpha=sum_e alpha_e K_e. The §56.7 rooted conditional cumulant row at every fixed n>=2,p>=1, and the same two-coefficient argument above, give
    ||kappa_Q(F_alpha,...,F_alpha)||_p <= C_(J,n,p)||alpha||_2^n.
The centered mark U_alpha=F_alpha-E[F_alpha|Q] therefore has ||U_alpha||_p<=C_(J,p)||alpha||_2 for all fixed finite p, by the even central moment partition formula. This is an actual collective bound independent of support cardinality in coefficient norm, not a bound on the uncentered retained mean.

Use the common aligned tests F_alpha,F_gamma. The exact covariance response is
    Cov_(p_t)(F_alpha,F_gamma)-Cov_(p_0)(F_alpha,F_gamma)
     = E[(r_t-1)U_alpha U_gamma|Q]
       - E[(r_t-1)U_alpha|Q] E[(r_t-1)U_gamma|Q].
Hölder/Jensen with the proven high moment likelihood and centered mark bounds give for fixed p,T and bounded ||k||,
    ||E[(r_t-1)U_alpha|Q]||_p <= C delta_k |t| ||alpha||_2,
    ||Cov_(p_t)(F_alpha,F_gamma)-Cov_(p_0)(F_alpha,F_gamma)||_p
        <= C (delta_k |t|+delta_k² t²) ||alpha||_2 ||gamma||_2.
Constants absorb the bounded flow exponential. These estimates hold also for the conditional kernel at an adaptive Q-measurable t, |t|<=T, with 2T supremum bounds; evaluation at V-dependent t is not a conditional probability transport. Real marks stated; complex by real/imaginary decomposition. No growing support loss, no bounded-test approximation. In particular one may sum the actual finite signed Casimir contact inventory before taking the response norm.

For actual moving mark F_alpha^t=F_alpha o Phi_t, the exact mean difference is
    E_(p_t) F_alpha^t - E_(p_0) F_alpha
       = E_(p_0)(F_alpha^t-F_alpha) + E_(p_0)[(r_t-1)F_alpha^t].
There is also an exact connected split:
    Cov_(p_t)(F_alpha^t,F_gamma^t)-Cov_(p_0)(F_alpha,F_gamma)
      = [Cov_(p_t)(F_alpha^t,F_gamma^t)-Cov_(p_0)(F_alpha^t,F_gamma^t)]
        + [Cov_(p_0)(F_alpha^t,F_gamma^t)-Cov_(p_0)(F_alpha,F_gamma)].
For fixed J, the first term admits the same small likelihood budget: original normalized single-coordinate derivative of each K_e has Lq<=C_(J,q) on its finite actual chart stencil by §56.5's vanishing-first-jet estimate and original local moments. Its absolute incidence is bounded uniformly in volume. P.83's deterministic row/column lift envelopes and Cauchy–Schwarz give ||X F_alpha||_q<=C ||alpha|| ||k|| (sum first over the finite derivative stencil, then apply the l2 Schur bound). Apply P.82's full-law pushforward likelihood to integrate along the flow: ||F_alpha^t-F_alpha||_q <= C_(J,q,T,||k||)|t| ||alpha|| ||k||. Conditional centering doubles this bound at most. Hence replacing U_alpha by the p0-centered moving mark retains a uniform coefficient bound with factor 1+C|t|||k||. The likelihood covariance term is small as above; the direct mark covariance term is NOT small just because the compensated conditional density is. It contains the actual surviving direct connected physical forcing. No uncentered retained covariance bound follows.

## P.375 — controlling cut and evidence

This separates at the actual fixed-depth conditional-kernel level: P.81 separated compensated score contacts (exact removal on admitted original raw-link placements); P.79–80 exceptional activity (scope as before); P.83 collective infinitesimal response and P.84 finite normalized likelihood response; direct transported mark changes and covariance of actual retained means. The last two feed §57's nonlinear mixed-leg forcing and reference/conditioning drift. They must still be bounded in a physical scale-normalized connected norm, or bypassed through actual direct common annular exclusion P.77. No claim that these conditional cumulant rows apply to the unconditional retained marginal or imply a positive invariant-mass floor. Physical calibration may multiply the coefficient norm by powers of a^-1; logarithmic gains alone cannot absorb it. Fixed-J constants do not cover J~log(1/a). Nongeometric failures, growing reflected Gram/dense words and independent continuum acceptance remain open. Both Clay flags false.

[Finite Agda identities](../../DASHI/Physics/YangMills/BalabanHorizontalLikelihoodResponseExact.agda) written in existing rational convention, conditional pending kernel; no new postulates. [Regression](../../scripts/check_ym_horizontal_likelihood.py) executed locally with 90s cap: 32000 exact rational checks and 280 numerical compact periodic reference controls PASS, checker blob 970b5fdb50241f6f8fdeb8d0e7117489bc6e20e8. Includes normalized likelihood, variance-relative Cauchy–Schwarz, exact connected drift including mean product, signed cumulant row, conditional likelihood derivative and uncompensated negative control. SVG source inspected, blob ff22e22d874455d366837cc034667f23973d5649. The exact and numerical finite controls do not independently prove continuous Wilson/halo hypotheses or the new analytic higher-moment estimate. No Agda/Lean executable, CI, master write, merge, subagents or ITIR tools. No Lean duplication. Concurrent P.83 reported controls retained, not independently rerun.
