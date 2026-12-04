# P0-A/B/C: actual full-Wilson thin-path erasure at physical scales

2026-12-04. Rechecked #1557 ac99da6227afee3efd6f6c918a2c9f16d844eff8 (concurrent actual axial score/marked jets and time-varying positive affine barrier), #1536 de3fefc9, #1444 269a096d, #1544 c87b36b2, #1556 61bb918a. Targeted master search. Use the existing full axial F19 path transport, YMClaySUNOneLinkHaarConvolutionSourceExact (exact zero-interaction Haar convolution), all-depth generated action score projection, and YMClayNativeThinHolonomyObstructionAveragedCarrierRepair20261202 (classical and Gaussian obstruction). The theorem below is for the ACTUAL normalized interacting original Wilson law, arbitrary frozen exterior, not only the quadratic reference. It resolves a route-selection issue across R01/R08/R09/E01/C01, not the physical mass-gap problem.

## 1. Exact distributed lift, all fields, no small-chart hypothesis

Let G be fixed compact connected simple, rho a faithful unitary rep of dimension n, invariant norm |X|²=Re Tr(d rho(X)†d rho(X))/n, bi-invariant diameter D_G. Original periodic 4D Wilson density exp(-S), S=beta sum_p s(U_p), s=1-Re Tr rho/n. Fine side L>=4. Consider a straight positive path of B distinct links, 1<=B<=L (use B<=L/2 for the ordinary disjoint coarse paths). No original plaquette contains two of these collinear links: parallel edges of any elementary plaquette are separated in a transverse coordinate, and its remaining edges have different orientation. Conditional on all other fine links, the path-link law is therefore the product of B genuine original one-link normalized Gibbs laws with arbitrary frozen staples. No assumption of independent links in the full law. Every path link touches six plaquettes.

For a segment of b path links U_1,...,U_b, let P_i=U_1...U_i, P_0=1, W=P_b. The triangular map to prefixes is a product Haar bijection, by the same bilateral Haar law as the existing F19 lift. Use the full distributed flow
    P_i(t)=exp(i t X/b) P_i, 1<=i<=b.
Here i is an integer index (NOT imaginary unit). Thus W(t)=exp(t X)W and exactly
    U_i(t)=P_(i-1)^-1 exp(t X/b) P_i.
All prefix translations on the internal b-1 coordinates preserve their Haar measure. This realizes the coarse left derivative at fixed exterior, with no Jacobian and without needing to commute noncommuting fine links. For every plaquette containing the varied segment, there is precisely one varied link. Inversion or a cyclic trace permutation does not affect the bound on the second derivative of the normalized trace: |d²/dt² s|<=|X|²/b² by unitarity and Hilbert-Schmidt Cauchy-Schwarz. Hence along this exact flow
    |d²S/dt²| <= 6 beta |X|²/b
globally. (For several disjoint paths varied simultaneously, the earlier four-slot estimate gives 24 beta sum_e |X_e|²/b_e; the one-path bound is sharper.)

Let p_b(W|exterior)>0 be the actual conditional product density w.r.t. normalized Haar. In prefix coordinates its numerator is the integral over internal prefixes of exp(-S_path). The exterior-only terms cancel; normalizer independent of W. Differentiating along W(t) and translating the internal prefix integration as above gives
    d²/dt² [-log p_b(exp(tX)W)]_(t=0)
       = E[S''|W,exterior]-Var(S'|W,exterior)
       <=6 beta |X|²/b.
Compact smooth finite Haar integration justifies this differentiation for each fixed beta,b; no interchange with a continuum limit. This is a POINTWISE upper bound, NOT lower Hessian coercivity. It holds for arbitrary exterior, including frustrated/rough staples, and all W. It improves the original single-pivot upper Hessian bound by 1/b. The lift is optimal among scalar splittings with sum of fractions one, by sum of squares >=1/b.

## 2. Uniform conditional density and exponential convolution improvement

Take a minimum point W0 of A_b=-log p_b on compact G. Every W is reached by a minimizing geodesic exp(tX)W0 of length <=D_G, with A_b'(0)=0. Integrating the upper Hessian gives
    osc A_b <=3 beta D_G²/b.
No absolute lower bound on its Hessian is needed. Since p_b has Haar mass one, its minimum<=1<=maximum, and consequently
    exp(-3 beta D_G²/b) <= p_b(W|exterior) <= exp(3 beta D_G²/b).
In particular choose
    n_beta=max(1,ceil(3 beta D_G²/log(3/2))).
Every length-n_beta straight segment conditional product density differs from Haar density 1 by at most 1/2 in L-infinity, uniformly in exterior. The actual long path conditional law factorizes over individual links, hence over these consecutive segments, with no shared plaquette between segments. For normalized densities p,q on G, write convolution relative to normalized Haar:
    (p*q)(w)=int p(u)q(u^-1 w) dH(u).
By the two bilateral Haar laws, writing r=p-1, s=q-1 gives exactly
    p*q-1=r*s,     ||r*s||_infty<=||r||_infty ||s||_infty.
A remaining segment with arbitrary probability density does not increase the sup norm of the centered convolution (both left and right Haar invariance). For B>=n_beta, concatenate floor(B/n_beta) whole segments and the remaining links. We obtain the uniform conditional theorem
    ||p_B(.|exterior)-1||_infty <= epsilon_B,
    epsilon_B=2^(-floor(B/n_beta)).
No bound epsilon_B<=1 is asserted for B<n_beta. This is actual full-source nonabelian conditional Haar erasure, not an estimate for a free reference or a finite subgroup. Prior art: compact Haar convolution and the original Wilson conditional; ordinary perimeter/self-energy renormalization of Wilson lines/loops is familiar. We do not claim novelty for perimeter renormalization or for the classical obstruction already owned. Here the specific quantitative argument uses the existing triangular F19 geometry and distributed lift, with all exterior configurations allowed. It gives an upper bound, not a sharp perimeter coefficient.

## 3. Whole retained carrier and surviving spectator information

Consider K mutually edge-disjoint straight coarse paths of equal length B, and let S denote all fine links outside these paths (not the full prefix/tail F19 spectator carrier; this is the untouched complement). For any path i the conditional density of W_i given ALL fine links off that path is within epsilon_B of 1. Conditioning instead on S and previously revealed path products is a mixture of those densities, because these conditions depend only on fine links outside path i. The tower property preserves both bounds. Sequential conditional density factorization thus gives, for every spectator configuration (using the continuous finite positive conditional versions) and Haar-almost every W,
    (1-epsilon_B)^K <= p(W|S) <= (1+epsilon_B)^K.
With delta_B=(1+epsilon_B)^K-1 (which also bounds 1-(1-epsilon_B)^K), the joint law of (S,W) differs from law(S) times independent product Haar by a relative density with absolute deviation <=delta_B. In particular for integrable actual spectator mark F(S) and bounded coarse test f(W),
    |E[F f]-E[F] int f dH^K| <= delta_B E|F| ||f||_infty.
Since the unconditional p(W) satisfies the same bounds, if delta_B<1,
    |E[F|W]-E F| <= 2 delta_B E|F|/(1-delta_B)
almost surely. All identities use the same original normalized interacting measure. No estimate on F depending on the interior path links is asserted.

At fixed physical block length ell>0, B a→ell and beta(a)=O(1+log(1/a)), with K bounded by any fixed polynomial in 1/a, epsilon_B and delta_B tend to zero faster than every power of a. The physical beta schedule is a hypothesis, not a constructed AF trajectory. Thus the retained bare thin-path carrier tends in TV to independent Haar on the selected finite physical graph, even jointly with untouched spectators. On fixed finite graph, the normalized generated thin action relative to product Haar tends uniformly to zero. With growing polynomial graphs its global oscillation is bounded by K log((1+epsilon_B)/(1-epsilon_B)), which also tends to zero. A nontrivial irreducible character of a simple coarse loop of distinct links has Haar expectation zero (integrate any once-occurring link using representation orthogonality), so the actual bare loop expectation is bounded by delta_B (or epsilon_B by directly conditioning on one loop edge). Polynomial rescaling cannot prevent that expectation from vanishing on this schedule. This is not a result about perimeter-renormalized loops, and does not exclude nontrivial continuum observables built from fine or averaged fields. Bare continuum Wilson lines require separate renormalization.

For a concrete same-law loss witness, choose a spectator-only elementary plaquette off the path grid (for B>=2 choose a plaquette with at least one transverse coordinate not on the coarse grid). From the earlier actual all-group microscopic moment/variance theorem (its reflection-compatible volume and log beta/L hypothesis), F=beta s_p has uniformly bounded L1 and Var(F)>=c_G>0. The conditional mean estimate shows Var(E[F|W])<= [2 delta_B E|F|/(1-delta_B)]². Exact total variance gives
    E Var(F|W) >= c_G-o(1).
Thus the actual projected mean loses this microscopic signal, which survives in the conditional fibre. This is NOT a fixed-physical-support renormalized noncollapse witness. It demonstrates quantitatively why covariance of the bare thin field cannot control arbitrary fine curvature/metric covariance without the conditional term and transported marks. The same conditional mean upper bound applies to any integrable spectator-only physical test with polynomially bounded L1; its physical noncollapse would still require proof.

## 4. Consequence for the whole P0-A/B/C proof

S04 exact all-depth axial transport is retained and strengthened. R01's bare thin generated action at fixed physical length is actually controlled in global oscillation, but it tends to the *Haar* action, not a nontrivial finite-coupling physical curvature reference. A proof of thin strong mixing can therefore be vacuous for the physical local-field sector. R08 conditional fluctuation term cannot be replaced by the retained mean, and R09 bare thin strong-coupling crossover cannot establish the needed continuum gap by itself. E01/C01 require actual transported/renormalized local fields, not bare path products. No decrement of the 60 open/partial ledger entries on the basis of this route obstruction.

Use the existing averaged nonlinear scheme or literal CMP98/119/122 route for physical coarse fields. The linear averaged construction distributes the observation over transverse paths, rather than a single one-dimensional fibre; the above single-path proof does not imply Haar erasure for that carrier. The earlier explicit/implicit native mean quadratic marginal equality, Gaussian all-depth constraints and W45 minimum remain the correct owners. Need actual nonlinear averaged Haar Jacobian/marked action with full spectator retention, common adjoint marginal and uniform higher-order remainder, generated regular/outer contraction and physical surviving-law decay. Alternatively retain exact thin F19 as a coordinate change ONLY, and evaluate the full original fine marks including spectator dependence and genuine renormalization, not a replacement measure. These are the selected routes for R01–R09, B01–B03 and C01–C07. No new endpoint framework.

SOTA boundary checked: Faria da Veiga and O'Carroll, Reports Math Phys 95 (2025), 303–380 (https://doi.org/ via journal record https://www.sciencedirect.com/science/article/pii/S0034487725000357), scaled stability/generating function and coincident singularity estimates; not physical renormalized Yang-Mills construction. Nature Reviews Physics 8 (2026), 86–97 doi:10.1038/s42254-025-00909-2, emphasizes remaining rigorous renormalization. Recent one-cube preprint (https://hexagonmath.org/2610.00341?version=1) concerns finite lattice/conditional continuum mixing; do not import its remaining open estimates. No claim of priority or Clay promotion.

## 5. Acceptance

scripts/check_ym_thin_path_conditional_haar.py commit 56442f31. Initial exact workload exceeded 90s; reduced the fixture campaign (direct enumeration B<=3; four quaternion fixtures per length through 32; 32 seeded convolution chains through 12). Final local OPENBLAS_NUM_THREADS=1 timeout 90s exit 0, 14,396 exact counted checks: 2,672 geometry/conditional Q8 convolution, 6,700 quaternion coefficient/lift checks, 5,024 centered convolution checks. Remote blob d23995eba8825dc4b30a440b5b5f683f0d53af85 equals local executed script. Exact discrete/jet checks do not constitute continuous Haar integration or kernel acceptance. No Agda executable, no CI, no new postulates. Mathematical proof source-written; the compact analytic differentiation/geodesic lemma and admitted all-depth convolution inequality still require native formalization. Both Clay flags false.
