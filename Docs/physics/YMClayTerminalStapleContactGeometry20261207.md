# P.44 — original one-link thermal contact and surviving relative-staple curvature

7 December 2026. Johl Brown / DASHI research direction and source-specific synthesis, assisted derivation. Preserve distinct JMD, meta-introspector and reviewed donor contributions, including P.42/43 concurrent owners. Original Wilson/Lüscher/Bałaban, classical compact Haar heat-bath (Creutz; Kennedy and Pendleton, Improved heatbath method for Monte Carlo calculations in lattice gauge theories, Phys. Lett. B 156 (1985), doi:10.1016/0370-2693(85)91632-6), elementary Hilbert variance, local Laplace estimates and Haar integration by parts separately credited. No novelty claim for SU(2) heat bath, Laplace method or virial calculus. BBLR physical-cube and integrated-response criteria retain original author attribution and conditional scope. Source-specific weld: actual incident Wilson energy -> conditional contact + local relative-staple Wilson loop geometry, with a collective original stationary bridge response and literal periodic mark replacement. No new physical actor.

Entry #1557 53c354aec764b0a31e64983c8b159207578c659f; #1536 a6c7d9b1, #1444 ae7fc107, #1567 affc5bba, #1579 7bf5f927, #1582 bba57016 metadata checked. Latest open-PR list inspected. Both supplied P.42/P.43 receipts reconciled with actual P.43 source and P.29. Master original SU2 coherent staple owner Docs/physics/YMClaySU2OriginalOneLinkCoherentStapleTail20261109.md (blob 8c4ad880791410ff9653941bbe92bffdd91caadb) and original F19 Hessian tower (blob 58423ce719e0167adf35febd510a4e1b5038b613) reopened. Reuse P.16/§9 sparse action moment, P.17 six-colour original stationary bridge, P.119 original score budget and P.175–179. Targeted audit, not exhaustive transitive proof replay.

Scope: fixed compact connected simple G and original faithful unitary representation rho with normalized Frobenius metric. Nonaliased original periodic Wilson lattice, or literal stationary extended triple and middle spatial link on the admitted stationary sparse-action moment calendar. All estimates conditional on that previously source-written moment and actual action/clock attachment; not a proof of the calendar. For each original link e orient its m=6 staples V_i so the real trace of each incident plaquette equals Re tr_rho(U V_i), with U the original positive link. All V_i depend only on its complement. Normalized s(P)=1-Re tr_rho(P)=||rho(P)-I||²/2, X_e=beta sum_i s(U V_i). Existing moment implies ||X_e||_p<=C_(G,p) for every fixed finite p, uniformly in volume and beta>=1 by finite incidence, Jensen/Hölder. For middle spatial link X_e includes adjacent temporal rows; do not omit them or identify X_e with the spatial plaquette observable alone.

## P.180 — exact ambient variance and actual surviving relative-staple loops

Write W_i=rho(V_i), M=m^-1 sum_i W_i. The original Hilbert variance identity gives exactly

    X_e = K_e + (beta m/2)||rho(U)-M*||²,
    K_e = (beta/m) sum_(i<j) s(V_i V_j^-1).             (180.1)

Here * on matrices is adjoint. Proof: sum_i ||rho(U)-W_i*||² = m||rho(U)-M*||² + (1/m)sum_(i<j)||W_i-W_j||², and unitarity identifies the pair terms with twice their original loop deficits. Every V_i V_j^-1 is a literal closed relative-staple path of at most six original legs, with possible cancellations, not independent plaquettes. Under original endpoint gauges these loops transform by common conjugation at the other endpoint. K_e is invariant and measurable outside e. This is valid even at rough configurations; 0<=K_e<=X_e.

Define Phi(U)=sum_i s(U V_i), d_e=min_U Phi(U), D_e=beta d_e, Y_e=X_e-D_e>=0. Equation (180.1) gives

    D_e = K_e + (beta m/2) dist(M*,rho(G))².             (180.2)

For aligned staples the ambient average differs from an actual group element by at most second order in the relative chord diameter. In detail normalize by W_1* and write the others as exp(A_i) in the embedded Lie algebra, with ||A_i||<=C max_j||W_j-W_1|| when the relative chords are sufficiently small. The matrix average is I+mean A_i+O(max||A_i||²), and exp(mean A_i) has the same linear part, so its distance is O(max||A_i||²). On the complement the same inequality with a larger fixed constant holds by compactness and the positive threshold. Let q=sum_(i<j)||W_i-W_j||²; then dist²<=C_G q² globally. Thus, pointwise,

    0<=D_e-K_e<=C_G K_e²/beta<=C_G X_e²/beta.           (180.3)

Consequently ||D_e-K_e||_p<=C_(G,p)/beta for all fixed p on the original moment calendar. No group convexity or independent curvature law assumed. For SU2 fundamental rep write S=sum V_i, R=|S|, then D_e=beta(m-R) (master owner) and m²-R²=sum_(i<j)|V_i-V_j|². The extra ambient normal residual is beta(m-R)²/(2m). General G (180.2) keeps this residual; do not replace an arbitrary mean matrix by a group element exactly.

## P.181 — actual conditional radial divergence and uniform thermal contact

At fixed exterior w the exact original conditional density of U is proportional to exp(-beta Phi(U)) dH(U). Choose a fixed sufficiently small relative-chord threshold for all V_i V_1^-1. The bad event is exterior-measurable. For any U, triangle inequality between U V_i and U V_1 shows that badness forces at least one original incident chord above half that threshold. The original sparse action bound and finite union give Pr(bad)<=C exp(-c beta). No frozen exterior independence.

On the good exterior, after rotating by V_1, Phi is a smooth perturbation of m s(U), whose unique global minimum at I has positive definite Hessian m times the original Lie metric. Faithfulness gives strict positive action away from I by compactness. Choose a small fixed coordinate ball with uniformly positive Hessian in exponential coordinates; small staple perturbation preserves this convexity and the exterior action separation. The global minimizer U_* is unique and lies in an inner ball. Uniform bounded derivatives of Phi, compactness and the implicit function theorem give a smooth minimizer on this good exterior parameter set. Use centered normal exponential coordinates z at U_* with fixed small radius and cut off inside the injectivity ball. Uniformly, Phi-d_e is comparable to |z|² there and is separated from zero outside a smaller fixed ball. In these coordinates Haar density has uniform upper/lower bounds, smooth bounded derivatives, and a local lower partition bound c beta^(-d/2) exp(-beta d_e), d=dim G, by integrating |z|<=c/sqrt(beta). The upper Gaussian integral yields conditional E |z|^r<=C_r beta^(-r/2) in the chart, and the exterior tail <=C beta^(d/2) exp(-c beta), which is <=C' exp(-c' beta). These statements use only compact local geometry and the actual one-link law.

Let the physical tangent vector field in the z chart be V(z)=chi(z) z/2 with cutoff chi=1 near zero; extend by zero outside and on bad exteriors. In the scaled metric of P.176 its normalized frame size is O(sqrt(beta)|z|). The vector field is smooth IN THE REFRESHED LINK for each exterior; no differentiability across the exterior goodness boundary is asserted or needed. It is equivariant under the original endpoint gauges by using the unique minimizer, bi-invariant metric and radial cutoff. Let h_e=delta_(mu_e|w) V, the actual conditional weighted divergence, so E_e h_e=0 exactly. Near the minimum, Taylor with uniform third derivatives gives

    d(beta Phi)(V) = beta z·partial_z Phi/2 = Y_e + O(beta |z|³),
    div_H V = d/2 + O(|z|).

The latter follows directly from the smooth Haar coordinate density and Euclidean radial divergence. Hence h_e=Y_e-d/2+O(beta|z|³+|z|). Outside this near region h_e and Y_e are O(beta), with exponentially small conditional probability on good exterior. Gaussian moments give for any fixed finite p>=1

    ||h_e-(Y_e-d/2)||_(p|w) <= C_(G,p) beta^-1/2      (good w).

On bad w use h_e=0 and the unconditional X_e higher moments with Cauchy–Schwarz against the sparse event; Y_e<=X_e, so the bad contribution is superpolynomially small. Thus on the actual original probability

    ||h_e-(Y_e-d/2)||_p <= C_(G,p) beta^-1/2,
    ||E_e Y_e-d/2||_p <= C_(G,p) beta^-1/2.            (181.1)

Here E_e is the original single-link conditional projection, not the endpoint retained marginal. In particular the exact conditionally centered contact r_e=X_e-E_e X_e=Y_e-E_e Y_e satisfies

    ||r_e-h_e||_p<=C_(G,p) beta^-1/2,
    ||r_e||_p+||h_e||_p<=C_(G,p),
    E_e r_e=E_e h_e=0.                                (181.2)

No global smoothness or full H1 budget on the exterior-dependent field is claimed. The conditional adjoint and these actual moment bounds suffice for the next bridge. This avoids the false inference that a local divergence field with a sharp exterior cutoff meets P.176's full product covariant derivative budget.

In the master SU2 fundamental chart with t=Re tr(U S/R), kappa=beta R, Y=kappa(1-t), use V=grad(beta Phi)/(2R) for R>0 in the scaled metric. On the unit S³, |grad t|²=1-t², Delta t=-3t, so the actual conditional divergence is exactly

    h = kappa(1-t²)/2 - 3t/2
      = Y-3/2+(3Y-Y²)/(2 kappa).

On R>=fixed positive threshold use uniform original moments; the actual bad R event is exponentially small by the master pointwise frustration cost and admitted sparse moment. This improves (181.1–2) to O(beta^-1) in SU2. No Bessel asymptotic or new SU2 heatbath theorem claimed.

## P.182 — actual periodic exterior mark replacement, including the signed normalization

Combine (180.3) and (181.1):

    E_e X_e = K_e+d/2+epsilon_e,
    ||epsilon_e||_p<=C_(G,p) beta^-1/2               (general G),
    ||epsilon_e||_p<=C_p beta^-1                   (SU2 fundamental).  (182.1)

The exact mark E_e X_e depends only on original staples, so this is a local exterior observable, no growing-cell sensitivity. Its finite-cutoff pairing with any exterior-measurable integrable test F (with appropriate product integrability) equals that of X_e:

    E[(X_e-E X_e) F] = E[(E_e X_e-E X_e) F].            (182.2)

This holds on the actual normalized original periodic source, for products of any fixed number of other marks supported outside e. In particular the centered conditional thermal part is an exact contact for these pairings. The normalized exterior mark is not a new independent Gibbs measure. A replacement in a reflected or ordered marked word is valid only when all other insertions are exterior-measurable relative to the refreshed link, including actual adjoint/overlap placement. Do not replace coincident marks by products of their conditional means. For several distinct marked stars one can apply (182.2) sequentially if each replacement's exterior support avoids the other refreshed links; on an independent colour this holds since no original plaquette contains two colour links. The noncontact geometric remainder K_e is an explicit actual sum of short closed relative Wilson paths. The error for a fixed microscopic stencil tends to zero by (182.1), including any pairing with uniformly bounded conjugate L^p test norms. For growing supports and calibrated coefficients a_e, the direct guaranteed noncentered error is C beta^-1/2 sum |a_e| (SU2 beta^-1); no l2 estimate for this exterior error is inferred from conditional independence. Exact conditional replacement retains that error without any approximation. In particular a microscopic O(beta^-1/2) estimate cannot be multiplied by physical volume or renormalization and presumed negligible.

## P.183 — collective thermal sector on actual stationary transfer, not auxiliary-time substitution

Use original P.17/P.178 six-colour middle bridge and W_i containing other middle links, both temporal link families and outer slices. At fixed W_i, same-colour single-link laws factor and the stars' exterior staples contain no other colour link. The functions r_e,h_e,r_e-h_e are each centered on their own conditional link. For deterministic coefficients a_e within a colour, orthogonality at fixed W_i gives

    ||sum_(e in colour) a_e r_e||²_2<=C sum |a_e|²,
    ||sum_(e in colour) a_e h_e||²_2<=C sum |a_e|²,
    ||sum_(e in colour) a_e(r_e-h_e)||²_2<=C beta^-1 sum |a_e|².

The same holds on original independent colours in the periodic law. SU2 improves squared error to beta^-2. No independence of W_i or external geometric marks needed. For the stationary middle-slice physical Hilbert space set M_r(X)=E[sum_e a_e r_e | X], M_h similarly. The original gauge invariance of each r_e,h_e makes these invariant. For invariant f(X) subtract its W_i conditional projection in each colour pairing; CS across colours and P.17 give

    |<M_r,f>_pi|² <= 12 C ||a||² <f,(I-P) f>_pi,
    |<M_r-M_h,f>_pi|² <= 12 C beta^-1 ||a||² <f,(I-P) f>_pi.    (183.1)

The same first bound holds for M_h. This is an actual inexpensive thermal sector and an error small in the physical negative norm, independent of number of source links, on the same stationary transfer and admitted moment calendar. In particular for H_a=-log P/a and E0>0,

    ||1_(0,E0](H_a) M_r||² <=12 C a E0 ||a||²,

and the analogous error estimate has the extra beta^-1 factor (beta^-2 SU2). In fixed physical time positive-separation covariance is <=12 C ||a||²/(n+1), n actual step count. For normalized physical calibration a||a||²->0 the projected thermal part disappears from fixed positive-energy bands; this need not hold for a general renormalized mark.

Define actual stationary centered incident energy mark M_X=E[sum_e a_e (X_e-E X_e)|X]. Exact split M_X=M_r+M_geom where M_geom=E[sum_e a_e(E_e X_e-E X_e)|X]. No interchange of periodic and stationary limits; actual temporal plaquettes in X_e and the conditional projection onto X are retained. This proves the explicit low-band comparison between the original energy mark and its exterior geometry, with error <=sqrt(12 C a E0)||a||. The mark M_geom contains all original relative-staple and ambient-normal corrections; replacing it by K_e uses only the explicit l1 error of P.182. No assertion that these energy marks form the entire selected dense word family or reproduce arbitrary continuum curvature smears.

## P.184 — decisive reverse cut and acceptance

P.42 gauge-redundant auxiliary gap and exact boundary-relative refresh, P.43 conditional shifts and divergence response stay canonical. P.180–183 are actual original local mark producers, not another abstract inverse: exact ambient variance on all configurations, near-group normal residual O(beta^-1) in fixed local moments, affordable conditional thermal divergence and exact periodic exterior replacement, collective same-stationary physical negative norm on thermal part. The surviving interacting relative-staple loops are gauge invariant, correlated and may carry infrared spectral weight. No claim that their contraction is known or that the physical mass gap follows. Next: consume actual relative-staple geometry under block/scale transport, retain all interactions, and prove calibrated joint connected response/strict physical margin OR direct normalized P.45 on the same selected dense words. For a growing-support mark require actual normalization and control of the exterior residual, not mere contact suppression. P.29 thermal criterion remains an alternative; selected-period mesh/period/width order and A/C reviewed scope, OPE/native and independent proof acceptance separate. Both Clay flags false.

Executed locally: OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_staple_contact.py returned 84095 exact assertions PASS, git hash-object b66bf321ece032bbea8b77ab6abb353607520aeb. Checks rational SU2 and SO3 ambient variance, relative-gauge invariance, exact SU2 radial algebra, finite conditional centered product/mark pairing; not continuous compact Haar integration, verification of uniform Laplace proof, actual stationary transfer or Agda/Lean kernel. Ordinary analytical proof written; no CI/master modification/merge.
