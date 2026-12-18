# P.36 — local folded heat kernel, intermediate source operator, and exact remaining tail

7 December 2026. Johl Brown / DASHI; JMD and original donor provenance separate. Entry #1557 a29eefb4; #1536 4a6e4cca; #1444 9e51dfa5. Latest relevant cross-pollination checked: #1567 dc63d515, Docs/proofs/PortfolioRelativeObservationWindowWeld20261207.md (bounded linear observation frame distinct from exact state reopening); #1579 a826f7d3, DASHI/Core/ResidualAlgebraTransportExact.agda (operation-specific consumer sufficiency); #1580 3a022559, Docs/proofs/E8ContinuousConsumerCompletion20261207.md (strong convergence distinct from uniform tail); #1582 33c17756 and #1559 c50c102 metadata and changed owners inspected. These inspire the consumer-specific cut, not premises proving Wilson physics. Reuse P.140–142, P.136, P.119 and P.127. All estimates refer to original Wilson conditional law on the alternative endpoint separator; its physical attachment is separate.

## P.144 — uniform local heat bound on the scalar folded graph

Let L0 be P.141's folded boundary graph with every orthogonal transport replaced by identity, one scalar component, all upper anchors retained. Its degree including killing edges is six (count incidences with multiplicity). The finite face graph obtained by deleting seam energies is the direct sum of products of three one-dimensional Neumann-lower/Dirichlet-upper paths. On a path of length n, the eigenvectors of the form sum_(j<n)(u_(j+1)-u_j)^2+u_n^2 are proportional to cos((j-1/2)(2k-1)pi/(2n+1)), k=1..n. The sum of squares of this cosine vector is (2n+1)/4, by the geometric cosine sum, including n=1. Thus each normalized component has squared magnitude <=4/(2n+1). P.141's eigenvalue lower bound c k²/n² gives the diagonal heat bound C/sqrt(s) for s>=1 by the Gaussian sum. Scalar product separation yields sup_x K_face(s;x,x)<=C s^(-3/2), uniformly in all three lengths. Off-diagonal bounds follow by semigroup Cauchy-Schwarz. For 0<s<1 the same bound holds after enlarging C, by contraction.

Let D be the direct sum face form and let E be the folded scalar form. For any real f and s>0, spectral calculus gives

    ||f||_2² <= s D(f) + <f,e^(-s L_face) f>
               <= s E(f) + C s^(-3/2)||f||_1².

Here the first inequality uses 1-e^-z<=z and the second uses the positive deleted seam energies and the face kernel bound (sum of face l1 norms squared <= total l1 norm squared). Optimizing s yields the dimension-three Nash inequality

    ||f||_2^(10/3) <= C' E(f) ||f||_1^(4/3).

The scalar folded semigroup is substochastic, since its generator is a symmetric finite weighted walk with nonnegative killing; this follows also from the nonnegative path expansion after shifting by six. For f=e^(-s L0) delta_x its l1 norm is <=1 and d||f||²/ds=-2 E(f). Integrating the resulting differential inequality gives ||f||²<=C s^(-3/2). Semigroup composition and Cauchy-Schwarz imply

    sup_(x,y) |e^(-s L0)(x,y)| <= C s^(-3/2).              (144.1)

This proves a local heat bound on the FOLDED graph, not pointwise semigroup order inferred from deleting seam energies. Killing more edges by taking a principal submatrix only decreases the nonnegative scalar kernel by the shifted walk expansion. Constants independent of cell sizes, periodic volume and seam positions.

## P.145 — local annealed low spectral mass on the true conditional score operator

Let A(q) be the original active pinned Hessian/covariance of P.141, 0<=A<=24 I (P.119). Write m_xy for the number of folded edges between x,y. The P.141 plaquette comparison gives the block estimates, on a site whose incident conditional mean chords are all <=delta,

    A_xx >= (6-C_G delta) I,
    ||A_xy|| <= (1+C_G delta)m_xy for x != y.

A_xy=0 away from graph edges. This follows by polarizing each two-slot reference Hessian and its trace error, not by an entrywise sign assumption. All blocks are in the original fixed Lie coordinate metric. At any principal ball Q of good sites, A_Q is PSD and <=24 I. Shift by M=24 (or any larger constant). Then the diagonal blocks of M I-A_Q have norm <=M-6+C_G delta, and the off-diagonal blocks are bounded as above. Iterated block matrix multiplication therefore dominates all powers of M I-A_Q, entrywise in block norm, by the corresponding powers of the nonnegative scalar matrix M I-(1+C_G delta)L0,Q+C'_G delta I, with C'_G sufficiently large. Multiplying the exponential series by e^-sM gives

    ||(e^(-s A_Q))_xx|| <= e^(C'_G delta s)
           (e^(-(1+C_G delta)s L0,Q))_xx
       <= C e^(C'_G delta s) s^(-3/2).                  (145.1)

The scalar restriction retains full diagonal degree, i.e. kills paths exiting Q. This is an actual good-ball estimate, not conditioning the original Gibbs law onto a different good-field ensemble.

For a deterministic active root x choose Q to be its graph ball of radius R=ceil(2e*24*s)+1. The diagonal blocks of A^j and A_Q^j agree for j<=R; each full and restricted operator has norm <=24. The exponential series tail is bounded by 2 sum_(j>R)(24s)^j/j! <=4*2^(-R) using j!>=(j/e)^j. Hence local full-vs-principal heat kernel difference is exponentially small in s. The graph ball has at most C(R+1)^4 sites: every folded edge joins active links with original tails at bounded microscopic lattice distance, and multiplicity of active directions per tail is bounded. Periodic aliases only reduce the count. By P.135/P.141 and union bound, the probability any ball site is bad is <=C_G(R+1)^4 exp(J-theta beta delta²/2). No independence needed. On this event use ||e^-sA||<=1. Consequently for s>=1, delta s<=1,

    E ||(e^-s A)_xx|| <= C_G [s^(-3/2)+(s+1)^4 exp(J-theta beta delta²/2)].

Use 1_[0,u](A)<=e e^(-A/u), s=1/u. With delta=beta^-1/4, delta<=u<=1, beta>=1, obtain

    sup_x E Tr (1_[0,u](A))_xx
      <= C_G [u^(3/2)+ beta exp(J-theta sqrt(beta)/2)].       (145.2)

This includes exact zero eigenvalues, and is uniform at arbitrary seams and thin faces without averaging x over the graph. It does not prove decay below delta; the local defect floor is explicit.

## P.146 — upgrade P.142 from trace density to uniform local and collective intermediate feedback

For a deterministic retained link unit direction k, b=B(q)k has support in a bounded number of active sites independent of volume or mesh. This is exactly P.127 mixed Ward/Hessian locality: only plaquettes touching the retained link can contribute; there are <=6 plaquettes, <=18 other links. ||b||<=24 by P.119. For any orthogonal spectral projection P, b*P b<=||b||² Tr(P_S P P_S), S this fixed stencil. This is the largest-eigenvalue <= trace bound on the positive compression, so no independence between random b and P is required. Applying (145.2) and dyadic bands with ratio four gives, for delta<=kappa<=eps<=1,

    sup_(local unit k) E k* B* A^dagger 1_(kappa,eps](A) B k
       <= C_G [sqrt(eps)+ beta exp(J-theta sqrt(beta)/2)/kappa].

Use P.136 exact annealed off-tail cancellation and at most 4 dim(G) retained directions per tail to upgrade the local diagonal bound to the operator norm:

    || E B* A^dagger 1_(kappa,eps](A) B ||
       <= C_G [sqrt(eps)+ beta exp(J-theta sqrt(beta)/2)/kappa].   (146.1)

This is the actual uniform collective deterministic-source estimate on the intermediate band, not merely a normalized trace. With kappa=delta=beta^-1/4, any eps(beta)>=kappa tending to zero gives a vanishing budget.

For eta>0 the complete ridge loss is the sum over lambda>0 of eta/(lambda+eta) times the corresponding feedback. By positivity, (146.1) and the P.119/P.136 annealed total-feedback cap 24, we obtain

    ||E Delta_eta|| <= ||E B* A^dagger 1_(0,kappa](A) B||
           + C_G [sqrt(eps)+beta exp(J-theta sqrt(beta)/2)/kappa]
           + 24 eta/(eps+eta).                            (146.2)

The first term is the sole unresolved spectral band for this receiver. For example eps=beta^-1/8 and eta=beta^-1/4 give vanishing last two terms. No estimate on the first term is smuggled in through counting, zero-mode deletion or interchange of beta and the eigenvalue limit.

## P.147 — exact remaining source-tail / gauge-frame cut

At fixed q define the score map F from eliminated coordinate vectors to centered conditional L². A=F*F; for a centered retained score f, b=F*f. On the positive eigenspaces the vectors Fv_lambda/sqrt(lambda) are orthonormal. Therefore

    k* B* A^dagger 1_(0,kappa](A) B k
        = || Pi_(normalized scores from (0,kappa]) f ||².

This is the exact physical-source-tail criterion for this score receiver. The desired uniform local bound is on normalized score overlaps, not the number of low eigenvalues, and not the coordinate size of F*f. P.134 already supplies an actual one-link obstruction to inferring this from small eigenvalues alone. The observation-frame and consumer-specific tail distinction from #1567/#1580 is relevant precisely here. Strong convergence for each finite fibre is insufficient on growing physical cells.

There is also a tempting false gauge-frame bypass: take the right-invariant eliminated derivative at the free head of an active normal link instead of its original left derivative at the pinned tail. The right score transforms by the independent free-head adjoint action and has zero covariance with a retained gauge-invariant-under-free-sites score, by Haar averaging. But the two score families are related by Ad(U_e) with eliminated-variable-dependent coefficients, not a q-measurable isometric change of finite coordinate frame. The pinned left score is itself invariant under the free-head gauge. Allowing the right-score coefficients to depend on the eliminated links recovers the original left direction (and can require divergence terms for more general fields); simply replacing the chart by constant right coefficients discards the very informative directions being estimated. This is an exact scope distinction, not a proof of zero original B.

For the same stationary readout, replacing a retained sigma-algebra by a smaller one cannot increase its conditional expectation norm, so a valid upper window bound compresses to the smaller readout. The needed lower low-band visibility does not follow; exact state reopening does not furnish an observation-frame constant. No statement that the four-dimensional endpoint separator has already been attached to that stationary transfer. Keep P.25's physical window and B1/B2 tied to the actual same readout, or use the direct P.45 route.

P0 next: derive a uniform normalized local overlap for (0,beta^-1/4] by actual covariant boundary divergence with defect/entropy control, or bypass that sufficient intermediate architecture with a genuine retained physical response estimate. Surviving generated connected forcing, strict physical margin, thermal occupation or direct P.45 and selected-actor attachment remain open. No identification of score span with entire physical Hilbert space. No A/C or Clay flag promotion.

Prior art: classical mixed-boundary discrete heat kernels, Nash inequality, positive walk expansion, spectral theorem and conditional projection. Original Wilson/Balaban and separate JMD/donor provenance. Source-specific local folded estimate and operator-norm weld attributed to Johl Brown/DASHI. Local exact finite regression scripts/check_ym_local_folded_heat.py: 15837 assertions PASS, blob 49d054ce0fcc571f3041fba6c8a44d686fd77e1b; tests path-power comparison, finite principal-ball agreement, rational tail/band budgets and additive-observation negative control. No continuous Wilson integration, independent analytic validation, Agda/Lean kernel acceptance, CI, master write or merge.
