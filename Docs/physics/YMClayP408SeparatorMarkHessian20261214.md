# TG114 — BC5-normalized separator mark and signed collective Hessian

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 33bafad0ebc1c2c59dff141d1fe6f78ea4d12b67. Reuse [TG113 GH1–6](YMClayP408GeneratedColumnHessian20261214.md), [TG68/74 and BC5](YMClayP408RetainedBridgeAmplification20261210.md), [P.63/P.277](YMClayTerminalPhysicalSeparatorResidual20261208.md) and P.98 original cubic zeta cumulant. Wilson, Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445; Lüscher, DOI 10.1007/BF01614090. Classical conditional partition differentiation, conditional variance, Haar integration by parts, Hölder, positive Gram/variational shorting and finite cyclic character orthogonality retain their ordinary attribution. New DASHI deduction is the BC5-relative weighted separator Hessian budget, not an original general covariance theorem. Prior JMD/meta-introspector/donor/reviewer provenance retained.

## SM1. Actual common endpoint weight

On the original complete periodic pair of reflected length-L bridges, keep both actual endpoint slices S=(X_0,X_L). Use TG68's five placement contrasts U=h0-2h2+h4 and V=h1-h3, for literal real translated slice multiplication (the original oriented path extension needs its own admitted representation). Let u=E[U|S], v=E[V|S]. The endpoint marginal pi has density K^L(x,y)^2/Tr K^(2L) with respect to reference product measure, with all pads and both arcs present. Thus E=E_pi u², D=E_pi v², R=E/D when D>0. The signed weight Phi=u²-R v² is centered, and E_pi u=E_pi v=0 by translation of the full periodic history. No division by u or v pointwise. Conditional expectation to S is the same under every exact intermediate marginal retaining S. In particular pull these endpoint marks back to TG113's retained law nu, choosing its eliminated nonincident family to avoid both endpoints. Let A=S_eff, s_e=D_e A, H_ef the symmetric normalized Haar Hessian of A.

## SM2. Weighted signed Schur interaction at the final separator

Integrate all intermediate retained labels Q outside S exactly, in raw compact product Haar coordinates (before quotient; use the actual equivalent original pair representation). A_S=-log int exp(-A) dQ, modulo constants. For endpoint derivatives e,f, differentiation under the compact integral gives

    s^S_e=E_nu[s_e|S],
    H^S_ef=E_nu[H_ef|S]-Cov_nu(s_e,s_f|S).        (SM2)

For any S-measurable integrable weight w this holds after multiplying by w and averaging. In particular w=v²/D is a probability tilt and w=Phi/D is the signed BC5 test of total mass zero. This is a second exact elimination identity, not an assertion that the TG113 switch locality persists through arbitrary-width elimination.

For clarity, take w=m²/D with m=u or v (the first has total mass R); real smooth endpoint marks and fixed cutoff. Define G_m=E_nu[w ss^T], C_m=E_nu[w Cov_nu(s,s|S)], B_m with entries E_nu[(m/D)((D_e m)s_f+(D_f m)s_e)]. Integration by parts with divergence-free normalized Haar directions gives E_nu[w H]=G_m-B_m. On the endpoint block this is the full symmetric identity. On any block touching an interior label i, use integration by parts in that interior direction, where D_i m=0. For distinct links the derivatives commute; for both directions on an interior link symmetrize. Hence on every block touching an interior label the weighted Hessian equals G_m exactly, and B_m vanishes there (even for a mixed endpoint-interior entry: E[s_i|S]=0 by integration by parts over the interior). Extend s^S by zero on the interior and H^S by zero outside the endpoint block. Conditional mean zero of interior scores and conditional orthogonality give

    G_m = E_nu[w s^S(s^S)^T]+C_m,
    E_nu[w H]-C_m = E_pi[w H^S] (extended by zero).       (SM3)

The full residual covariance C_m is positive semidefinite for each nonnegative mark weight. It includes all collective score fluctuations in the integrated interior, with no independent-column replacement. Variational shorting of G_m over deterministic interior directions therefore dominates the endpoint Gram E_pi[w s^S(s^S)^T], with no invertibility assumption. The signed difference C_u-R C_v need not be positive. A signed relative endpoint Hessian is the difference of the two exact SM3 identities, not a sum of absolute spatial interactions. Neither the marked score Gram nor its shorted form has been identified with the physical BC5 transfer loss.

## SM3. Put the direct interaction against D, not an absolute norm

For fixed p>=1 use GH6 on deterministic coefficient arrays alpha,gamma (each including its normalized Lie labels), for the actual direct tail T_d=sum_{e,f:d_t>=d} alpha_e H_ef gamma_f. Then with M_m=||m||_infinity and N_m=E_pi m², interpolation gives

    ||m²/D||_(p') <= (N_m/D)^(1-1/p) (M_m²/D)^(1/p).

If N_m=0 omit that term. Consequently

    |E_nu[(Phi/D) T_d]|
      <= C exp(-sigma d)||alpha||_2||gamma||_2
         [R^(1-1/p)(M_u²/D)^(1/p) + R(M_v²/D)^(1/p)].       (SM4)

This pays the direct signed relative Hessian tail on any calendar on which the displayed RHS tends to zero: e.g. d>=tau/a, polynomial coefficient and mark caps, bounded R and D bounded below by an inverse polynomial, including fixed j with a nonzero limiting D under the stated caps. More generally keep the explicit log(M_m²/D) and R terms; no interchange of fixed-j and moving late j. No estimate of a random direction or Hessian supremum. This is strictly a relative direct-tail estimate on the retained law, not relative locality of H^S.

## SM4. Complete signed zeta term and moving separator mark

For any real deterministic contraction T of an actual retained Hessian or conditional covariance entry, let ZF=sum_{r=0}^2 zeta^r F^(r), zeta=exp(2pi i/3), on three independent copies of the full retained law. The existing cubic identity gives, since u,v are centered,

    E_nu[(Phi/D) T]
        = E[( (Zu)^2 - R (Zv)^2 ) ZT]/(3D).               (SM5)

The neutral score is retained; the unit character is not a zero-amplitude mode. If the marks are not centered, explicitly restore the two mean-times-covariance terms. Complex marks require the Hermitian/polarized identity rather than these real squares. This formula applies also to the C term in SM2, without treating its spatial contributions as independently normalized.

For an actual smooth moving retained mark F whose conditional mean is m=E_nu[F|S], the endpoint derivatives (distinct links, or symmetrized) obey

    D_e m = E[D_e F|S]-Cov(F,s_e|S),
    D_e D_f m = E[D_e D_f F|S]
      -Cov(D_e F,s_f|S)-Cov(D_f F,s_e|S)
      -Cov(F,H_ef|S)+cum(F,s_e,s_f|S).                   (SM6)

The last conditional cumulant equals one third of the conditional three-replica cubic phase expectation, using three independent Q completions at the same S. The direct Hessian appears with its original negative sign. For the original U,V first use exact block conditional marks on the TG113 retained law, then apply this identity (including their explicit contact derivatives). This retains every generated factor and common likelihood; it does not assume those derivatives have uniform relative moment bounds.

SM2–6 isolate the collective channel: even if the direct long-time H entry is negligible relative to D, the conditional covariance of the two end scores and the conditional marked cubic response can survive via short-time spatial interactions. The signed BC5 pairing is explicit, but their relative size/sign and a uniform physical lower margin remain open. Do not add a compulsory score-Gram criterion. The required producer remains E_j>=delta_G D_j-o(D_j) on the admitted physical calendar, or an existing sufficient P.408/thermal route. A0/C1/G1, reconstruction and V1/V2 remain separate. Both Clay flags false.

## SM5. Executed controls and slow collective obstruction

For a symmetric positive two-state transfer with eigenvalues 1 and lambda_n=1-1/n² and real diagonal mark (1,-1), choose a=1/n, b=2n, and zero outer padding. The actual BC5 ratio is (1-lambda_n^(2n))²/lambda_n^(2n). Bernoulli gives 1-lambda_n^(2n)<=2/n; lambda_n^(2n) tends to 1, so the ratio is O(n^-2) and tends to zero at a fixed physical cell length. This local positive transfer is a countercontrol to deriving a margin from locality/positivity alone, not a Wilson counterexample.

Local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_separator_mark_hessian.py: 2,064 exact rational assertions PASS. Includes 48 coupled positive two-spin transfer cases with spatial magnetic weights and unequal pads; six physical-clock slow transfers; 30 finite nonuniform conditional joint fixtures with source partition derivatives, weighted signed covariance, orthogonal score split and exact C3 phase group-ring evaluation. Executed checker Git blob 844725de52877bbb0a6ea3aefefc41edf68fb664. Local slow-mode logarithmic figure rendered and inspected. These checks are finite algebra and discrete-source controls, not continuous Haar integration or a test of the physical Wilson relative margin. Lean scalar identities source-written only; kernel unavailable. No manual CI or merge.
