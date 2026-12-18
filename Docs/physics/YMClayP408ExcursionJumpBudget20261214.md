# TG163 — Uniform Brownian-duration comparison for the actual SU(2) electric score

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry [PR #1589](https://github.com/chboishabba/dashi_agda/pull/1589) 98993f275b2074b40054d7b66748afbfc0cb07c8. Continue the existing actual signed physical response, [TG55–64 JS2–10](YMClayP408RetainedBridgeAmplification20261210.md), [TG143](YMClayP408TerminalBandCut20261214.md) and [TG162](YMClayP408BridgeFilter20261214.md). TG161–162's auxiliary constructions are not strengthened here. Reuse TG55–56's exact Dirichlet boundary heat-kernel representation and TG61's actual marked variance telescope, with the original full magnetic factors, both periodic arcs and contact terms. Classical prior art: Cameron and Martin, On transformations of Wiener integrals under translations, DOI 10.2307/1969276; Revuz and Yor, Continuous Martingales and Brownian Motion, third edition, chapters XIII–XIV on Bessel processes and excursions, DOI 10.1007/978-3-662-06400-9; standard Feynman–Kac, Dirichlet heat kernel, Gaussian entropy shift, Bessel recurrence/Wronskian and large-argument asymptotics (DLMF §§10.28,10.40). Physical conventions Wilson DOI 10.1103/PhysRevD.10.2445 and Lüscher DOI 10.1007/BF01614090. The uniform-duration shift estimate, its application to the literal positive Wilson electric jump comparison, and its use in JS5 are DASHI deductions. Preserve prior JMD, donor, meta-introspector and reviewer attribution, not a new priority claim for Brownian excursion theory. No independent proof acceptance.

![Boundary occupation and original electric score budget](figures/YMExcursionJump.svg)

## EJ1. The literal electric measure, without a jump-duration cutoff

Use the defining SU(2) electric convolution with coefficients I_(j+1)(beta)/I_1(beta). In TG55 notation D is the positive link Laplacian, A=-log C_beta, E=beta partial_beta log C_beta. The two nonnegative Brownian subordination densities are k_E(t)=k_beta(t) and k_A(t)=int_beta^infinity k_b(t) db/b. TG56 gives k_b(t)=lim_(x,y downarrow0) H_b(t;x,y)/(xy), H_b the Dirichlet heat kernel on the positive half-line for -partial_x^2+1+b^2 exp(-2x). The free comparison k_0(t)=exp(-t)/(sqrt(4 pi) t^(3/2)) follows from the reflected Gaussian heat kernel. Thus by Feynman–Kac and the boundary-to-boundary limit of the killed Brownian bridge,

    k_b(t)/k_0(t) = E exp(-b^2 I_t),
    I_t = int_0^t exp(-2 |B_s|) ds,                     (EJ1)

where B is a three-dimensional zero-to-zero Gaussian bridge of duration t, with independent coordinates and variance 2s(1-s/t). The radial bridge identity is the classical BES(3) excursion identity with the variance-two convention. One justification of the boundary limit is the killed free transition kernel Doob transform by x; the endpoint bridge densities agree with BES(3) bridge densities, extending continuously to zero endpoints, with weak convergence on continuous paths. The functional in EJ1 is bounded continuous at fixed t and b. The constant 1 in the half-line operator contributes the same exp(-t) on both sides. The auxiliary duration t is NOT the physical time, the original lattice spacing, or the original thermal period.

For every beta>=1 and t>0 the new result is

    k_E(t) <= (800 beta + 1) k_A(t).                     (EJ2)

Together with existing TG63 it is valid with the minimum of 800 beta+1 and 2(1+beta^2 t). Unlike JS8 alone, this comparison is uniform over all t and needs no omitted electric derivative.

## EJ2. A uniform boundary occupation budget

Write F_t(u)=-log E exp(-u I_t). This is nonnegative, differentiable, concave in u>=0, F_t(0)=0 and F'_t(u)=E_u I_t for the normalized tilt; the second derivative is -Var_u(I_t). At beta>=1 let L=log(1+beta). On the first half of the bridge choose a deterministic translation in one vector direction of length h(s), reflected on the second half:

    h(s)=log(1+beta s),                 0<=s<=1;
    h(s)=L sqrt(s),                     1<=s<=beta^2;
    h(s)=L beta,                       s>=beta^2.

Use h(min(s,t-s)) on [0,t]. The pieces agree at their joins, including beta=1. The translated Gaussian bridge remains zero at both endpoints; this is an admissible absolutely continuous Cameron–Martin shift for each t, with entropy cost (1/4) int |h'|^2 ds because the bridge variance convention is two. On the first half the variance v=2s(1-s/t) lies between s and 2s. The half shift energy is bounded by

    int_0^1 beta^2/(1+beta s)^2 ds
       + int_1^(beta^2) L^2/(4s) ds
    <= beta + (L^2/2) log beta <= 3 beta.

For the last inequality use u=log beta>=0, L<=u+1, (u+1)^3 exp(-u)<=27/e^2<4. The two-sided entropy is therefore <=3 beta/2. This bound also covers t shorter than either joining point.

The shifted Gaussian occupation admits an explicit integral estimate. For 0<s<=1 use |B+h e1|>=B_1+h and Gaussian exponential moments, giving E exp(-2|B+h e1|)<=exp(4)/(1+beta s)^2. Its integral is <=55/beta. For 1<=s<=beta^2 split the Gaussian position z at |z|=h/2. Outside, exp(-2|z|)<=exp(-h). Inside, the Gaussian density is <=(2 pi s)^(-3/2) exp(-h^2/(16s)); integrate exp(-2|z|) over all R^3 (integral pi), and use pi/(2 pi)^(3/2)<1. Thus

    E exp(-2|B+h e1|) <= exp(-L sqrt(s))+s^(-3/2) exp(-L^2/16).

The first term integrates from 1 to infinity to 2 exp(-L)(1/L+1/L^2)<=12/(1+beta), since L>1/2. The second is bounded in integral by 2 exp(-L^2/16)<=110/(1+beta), by completing the square L-L^2/16<=4. For s>=beta^2 the shifted Gaussian density without its exponential factor gives an integral at most int_(beta^2)^infinity s^(-3/2) ds=2/beta. Each of these bounds remains valid after restricting to the actual first half. Reflection now gives

    E_shift I_t <= 358/beta,
    KL(shift || original bridge) <= 3 beta/2.

Apply the entropy variational inequality to the bounded potential beta^2 I_t. Equivalently apply Jensen after changing to the translated Gaussian path law. This gives

    F_t(beta^2) <= beta^2 E_shift I_t + KL <= 400 beta.
    F'_t(beta^2) <= F_t(beta^2)/beta^2 <= 400/beta.      (EJ3)

No assertion that a typical Wilson configuration lies in a Gaussian chart is involved: the Gaussian bridge is an exact representation of the scalar Dirichlet heat kernel, not of the four-dimensional gauge measure. No large-t asymptotic or small beta expansion was used in EJ3.

Differentiating EJ1 for finite t gives -partial_b log k_b(t)=2b F'_t(b^2)<=800 for b>=1. Consequently k_(beta+z)(t)>=exp(-800z) k_beta(t). Integrate the FULL positive coupling interval:

    k_A(t)/k_E(t) >= int_0^infinity exp(-800z)/(beta+z) dz
                  >= 1/(800 beta+1).

The last step is Jensen on an exponential random variable of rate 800, whose mean is 1/800. This proves EJ2. It also supplies a uniform logarithmic coupling derivative bound on the exact boundary jump density. All comparisons survive arbitrary nonnegative closure/vacuum/mark weights, because they compare the scalar densities before subordination on a common link.

## EJ3. Sharp order from the long-duration limit

The linear beta dependence in EJ2 cannot in general be replaced by a universal constant in a pointwise all-duration density comparison. At fixed b>0, as t tends to infinity, the initial and reversed final compact portions of B converge jointly to two independent three-dimensional Brownian motions of variance two, by their Gaussian covariance and tightness. The expected middle occupation, outside distance R from both endpoints, is at most C R^(-1/2), uniformly in t>=2R, by the same unshifted Gaussian density bound used above. This proves convergence in distribution of I_t to the sum of two independent infinite-time radial occupations, and convergence of the bounded Laplace transforms.

For a three-dimensional variance-two Brownian motion started at radius x let u_b(x) be the expected exp(-b^2 int exp(-2|B_s|) ds) over its infinite future. The radial equation is u''+2u'/x=b^2 exp(-2x)u with u regular at zero and u tending to one at infinity. Put w=x u. The explicit solution is

    w(x)=K_0(b exp(-x)) - (K_0(b)/I_0(b)) I_0(b exp(-x)).

Here K_0,I_0 are modified Bessel functions, NOT the physical transfer or electric generator. The solution has w(0)=0, w(x)/x->1, and solves w''=b^2 exp(-2x) w. It is nonnegative and u<=1 by the ODE maximum principle, or by applying the bounded Feynman–Kac martingale to u and using transience. Smoothness at the origin follows from w''(0)=0; at infinity use the small-argument Bessel expansions. The Wronskian identity I_0(b) K_1(b)+I_1(b) K_0(b)=1/b gives u_b(0)=w'(0)=1/I_0(b). Hence

    lim_(t->infinity) k_b(t)/k_0(t) = I_0(b)^(-2).

For dominated convergence of the subsequent db/b integral, take t>=1 and b>=2. On the event sup_(s<=1/4)|B_s|<=log(b)/2 we have I_t>=1/(4b). The complement has probability <=C exp(-c log^2 b), uniformly in t>=1, by the representation B_s=sqrt(2)(W_s-s W_t/t) and Gaussian maximum tails on [0,1/4]. Therefore the integrand ratio is bounded by exp(-b/4)+C exp(-c log^2 b), integrable against db/b. The finite remaining coupling interval is bounded by one. Consequently

    lim_(t->infinity) k_E(t)/k_A(t)
      = I_0(beta)^(-2) / int_beta^infinity I_0(b)^(-2) db/b
      = 2 beta (1+O(1/beta)) as beta->infinity.          (EJ4)

The last equality follows from I_0(b)=exp(b)/sqrt(2 pi b) (1+O(1/b)). This is sharp order of the pointwise comparison, not a claim of an optimal constant for finite t. It concerns scalar subordination times, not low physical frequencies or mass.

## EJ4. Return to the actual signed periodic coupling response

In JS3/JS5 retain the common global Z, both blank arcs, original contact terms, f,g, oriented weight W and W^transpose, d=ell(x)-ell(y), T=tanh(d/2), and S=W+W^transpose. Write K_* = 800 beta+1 (a scalar comparison coefficient, not a transfer). The positive kernel comparison EJ2 passes through the actual Haar subordination to J_E<=K_* J_A for every link, and then to the sum over links. With the original per-link log oscillation D_log<=C_G beta from TG61, use its exact full-arc gradient telescope L_F,L_G. The COMPLETE signed mixed contribution, with no Brownian-time truncation, satisfies

    |sum_electric int Bmix dr|
       <= (K_*/2 + D_log/4) sqrt(L_F L_G)
       <= C beta sqrt(L_F L_G).                         (EJ5)

Indeed Bmix=int S (J_E/4-J_A d T/8) Delta f Delta g and TG61 gives int J_A S |Delta f Delta g|<=2 sqrt(L_F L_G) over the entire arc, including the actual closure. This pays the entire mixed gradient term at its correct order in the comparison coefficient, removes the artificial tail and improves JS9's O(beta^2 U) to O(beta). With beta logarithmic in the mesh and U=log^2(1/a), the previous coefficient was O(log^4(1/a)). This is a real finite-cutoff analytic improvement on the original signed score, not a new conditional projector.

On the separately admitted TG57 stationary eigenpair, L_F=L_G=1-rho^2 and rho dot g=-int(P+J+Bmix), g=-log rho, dot=beta partial_beta. For rho>=1/2, the mixed part of partial_beta g therefore has magnitude <=C' g, since 1-rho^2<=2g. No other part of the tangent has been bounded by this statement, and no interchange with periodic mesh-first traces is allowed. The global beta derivative includes the magnetic and electric terms together; it is NOT the spatial-only restoration derivative at fixed temporal beta.

## EJ5. Backward edge and exact remaining B2/L5 payment

Return to TG143 TB3 on the original calibrated fixed-smear family and late order. Neither EJ5 nor the preceding local representation ensures sqrt(L_F L_G) is O(D) uniformly on that calendar. In particular the complete signed geometric-mean potential, the asymmetric current and the endpoint/contact contributions in JS2–3 must still be controlled jointly with the original normalization, relative to the actual D (or give a direct positive compact-band share). Even a linear beta coefficient can diverge before the late limit; it is invalid to claim a positive common physical floor from EJ5. The earlier TG159 and TG162 controls remain intact. This does NOT introduce a new compulsory electric route; original P.408 and TG143 direct compact-band exclusion remain primary. No change to A0.1, A0.2/C1, G1, B1/B3, acceptance or the original 60-row crosswalk. Both Clay flags false.

## Verification

[Python/SymPy checker](../../scripts/check_ym_excursion_jump.py): OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python, 12,011 exact rational/symbolic assertions plus 375 numerical diagnostics PASS. Executed blob bf02dec962d64b374b61c384b6867169281abaa6. Exact shift energy and scalar tangent calculations, rational constant enclosures, short/long comparison arithmetic; numerical noncentral Gaussian radial integrals, finite-difference Dirichlet heat kernels and scaled I0 limiting ratio. The finite-difference diagnostics are not rigorous continuum enclosures. The [diagram](figures/YMExcursionJump.svg) was rendered and inspected, blob 7cff35d61d108fc3e8c5b517945c5d49d6d5af89. Scalar source written in the existing [Lean owner](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean); this does not formalize the entire stochastic representation, no local Lean/Agda executable, no kernel replay, CI, full four-dimensional continuous Wilson integration, independent review or master mutation. Maintain [roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg163--uniform-electric-jump-budget-on-the-actual-signed-response) and [Paper 3](../papers/live/Paper3YangMillsClayDraft.md).
